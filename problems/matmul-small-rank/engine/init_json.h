/* Small, bounded JSON reader for --init. No external JSON library is needed.
 * Token subtrees have exclusive end indices; metadata is parsed but ignored. */
typedef struct { const char *s; size_t len; int end, count; char type; } JsonToken;
typedef struct { const char *p; JsonToken *t; int used, cap; } Json;

static void json_space(Json *j) {
    while (*j->p && strchr(" \t\r\n", *j->p)) ++j->p;
}

static bool json_value(Json *j, int depth) {
    json_space(j);
    if (depth > 64 || !*j->p || j->used == j->cap) return false;
    int id = j->used++;
    JsonToken *t = &j->t[id];
    t->s = j->p; t->type = *j->p;
    if (*j->p == '{' || *j->p == '[') {
        char close = *j->p++ == '{' ? '}' : ']';
        json_space(j);
        if (*j->p != close) for (;;) {
            if (close == '}') {
                json_space(j);
                if (*j->p != '"' || !json_value(j, depth + 1)) return false;
                json_space(j);
                if (*j->p != ':') return false;
                ++j->p;
            }
            if (!json_value(j, depth + 1)) return false;
            ++t->count;
            json_space(j);
            if (*j->p != ',') break;
            ++j->p;
        }
        if (*j->p != close) return false;
        ++j->p;
    } else if (*j->p == '"') {
        ++j->p;
        while (*j->p && *j->p != '"') {
            if ((unsigned char)*j->p < 32) return false;
            if (*j->p++ == '\\') {
                if (!*j->p) return false;
                if (*j->p == 'u') {
                    ++j->p;
                    for (int k = 0; k < 4; ++k) {
                        if (!*j->p || !strchr("0123456789abcdefABCDEF", *j->p)) return false;
                        ++j->p;
                    }
                } else {
                    if (!strchr("\"\\/bfnrt", *j->p)) return false;
                    ++j->p;
                }
            }
        }
        if (*j->p != '"') return false;
        ++j->p;
    } else if (*j->p == '-' || (*j->p >= '0' && *j->p <= '9')) {
        t->type = 'n';
        if (*j->p == '-') ++j->p;
        if (*j->p == '0') ++j->p;
        else {
            if (*j->p < '1' || *j->p > '9') return false;
            while (*j->p >= '0' && *j->p <= '9') ++j->p;
        }
        if (*j->p == '.') {
            ++j->p;
            if (*j->p < '0' || *j->p > '9') return false;
            while (*j->p >= '0' && *j->p <= '9') ++j->p;
        }
        if (*j->p == 'e' || *j->p == 'E') {
            ++j->p;
            if (*j->p == '+' || *j->p == '-') ++j->p;
            if (*j->p < '0' || *j->p > '9') return false;
            while (*j->p >= '0' && *j->p <= '9') ++j->p;
        }
    } else {
        const char *lit = *j->p == 't' ? "true" : *j->p == 'f' ? "false" : "null";
        if (strncmp(j->p, lit, strlen(lit))) return false;
        j->p += strlen(lit);
    }
    t->len = (size_t)(j->p - t->s); t->end = j->used;
    return true;
}

/* Decode escapes for schema keys, including ASCII \uXXXX spellings. */
static bool json_equal(JsonToken t, const char *s) {
    if (t.type != '"') return false;
    const char *p = t.s + 1, *end = t.s + t.len - 1;
    while (p < end) {
        unsigned c = (unsigned char)*p++;
        if (c == '\\') {
            c = (unsigned char)*p++;
            if (c == 'u') {
                c = 0;
                for (int k = 0; k < 4; ++k) {
                    unsigned h = (unsigned char)*p++;
                    c = c * 16 + (h <= '9' ? h - '0' : (h | 32) - 'a' + 10);
                }
            } else if (c == 'b') c = '\b';
            else if (c == 'f') c = '\f';
            else if (c == 'n') c = '\n';
            else if (c == 'r') c = '\r';
            else if (c == 't') c = '\t';
        }
        if (!*s || c != (unsigned char)*s++) return false;
    }
    return !*s;
}

static int json_field(Json *j, int obj, const char *key) {
    if (obj < 0 || j->t[obj].type != '{') return -1;
    int found = -1;
    for (int i = obj + 1; i < j->t[obj].end;) {
        int value = i + 1;
        if (json_equal(j->t[i], key)) {
            if (found >= 0) return -1; /* duplicate schema key */
            found = value;
        }
        i = j->t[value].end;
    }
    return found;
}

static int json_integer(Json *j, int id, int max) {
    if (id < 0 || j->t[id].type != 'n') return -1;
    JsonToken t = j->t[id];
    int value = 0;
    for (size_t k = 0; k < t.len; ++k) {
        int digit = t.s[k] - '0';
        if (digit < 0 || digit > 9 || value > (max - digit) / 10) return -1;
        value = value * 10 + digit;
        if (value > max) return -1;
    }
    return value;
}

static bool json_matrix_read(Json *j, int id, int rows, int cols, uint64_t *mask) {
    if (id < 0 || j->t[id].type != '[' || j->t[id].count != rows) return false;
    *mask = 0;
    int row = id + 1;
    for (int r = 0; r < rows; ++r) {
        if (j->t[row].type != '[' || j->t[row].count != cols) return false;
        int cell = row + 1;
        for (int c = 0; c < cols; ++c) {
            int v = json_integer(j, cell, 1);
            if (v < 0) return false;
            *mask |= (uint64_t)v << (r * cols + c);
            cell = j->t[cell].end;
        }
        row = j->t[row].end;
    }
    return *mask != 0;
}

static bool read_init(FILE *file, Format f, Term *terms, int *rank) {
    enum { MAX_JSON = 8 * 1024 * 1024 };
    char *buf = malloc(MAX_JSON + 1);
    if (!buf) die("out of memory");
    size_t size = fread(buf, 1, MAX_JSON, file);
    bool ok = !ferror(file) && size < MAX_JSON && !memchr(buf, 0, size);
    buf[size] = 0;
    /* A valid token occupies at least one source byte. */
    Json j = {.p = buf, .cap = (int)size + 1};
    j.t = calloc((size_t)j.cap, sizeof(*j.t));
    if (!j.t) die("out of memory");
    if (ok) ok = json_value(&j, 0);
    json_space(&j);
    if (*j.p) ok = false;
    if (ok) {
        int fmt = json_field(&j, 0, "format"), ring = json_field(&j, 0, "ring");
        int ts = json_field(&j, 0, "terms");
        int r = json_integer(&j, json_field(&j, 0, "rank"), CAP - 2);
        ok = fmt >= 0 && ring >= 0 && ts >= 0 && r > 0;
        if (ok) ok = j.t[fmt].type == '[' && j.t[fmt].count == 3 &&
            json_integer(&j, fmt + 1, 64) == f.n &&
            json_integer(&j, j.t[fmt + 1].end, 64) == f.m &&
            json_integer(&j, j.t[j.t[fmt + 1].end].end, 64) == f.p &&
            json_equal(j.t[ring], "F2") && j.t[ts].type == '[' && j.t[ts].count == r;
        if (ok) {
            int term = ts + 1;
            for (int t = 0; t < r && ok; ++t) {
                ok = json_matrix_read(&j, json_field(&j, term, "U"), f.n, f.m, &terms[t].f[0]) &&
                     json_matrix_read(&j, json_field(&j, term, "V"), f.m, f.p, &terms[t].f[1]) &&
                     json_matrix_read(&j, json_field(&j, term, "W"), f.n, f.p, &terms[t].f[2]);
                term = j.t[term].end;
            }
            if (ok) ok = check_terms(f, terms, r);
            if (ok) *rank = r;
        }
    }
    free(j.t); free(buf);
    return ok;
}
