CC      ?= gcc
CFLAGS  ?= -std=c11 -O3 -march=native -Wall -Wextra -Wno-unused-parameter
LDFLAGS ?=

fg: fg.c init_json.h
	$(CC) $(CFLAGS) -o $@ $< $(LDFLAGS)

# portable build (no -march=native), used by CI
fg-portable: fg.c init_json.h
	$(CC) -std=c11 -O3 -Wall -Wextra -o fg $<

selftest: fg
	./fg --selftest

test: fg
	python3 test_cli.py
	python3 test_combine.py

check: selftest test

fg-sanitize: fg.c init_json.h
	$(CC) -std=c11 -O1 -g -Wall -Wextra -Wpedantic -fsanitize=address,undefined -fno-omit-frame-pointer -fno-pie -no-pie -o $@ fg.c

sanitize: fg-sanitize
	ASAN_OPTIONS=detect_leaks=0 ./fg-sanitize --selftest
	ASAN_OPTIONS=detect_leaks=0 FG_BINARY=./fg-sanitize python3 test_cli.py

clean:
	rm -f fg fg-sanitize

.PHONY: selftest test check sanitize clean fg-portable
