CC      ?= gcc
CFLAGS  ?= -std=c11 -O3 -march=native -Wall -Wextra -Wno-unused-parameter
LDFLAGS ?=

fg: fg.c
	$(CC) $(CFLAGS) -o $@ $< $(LDFLAGS)

# portable build (no -march=native), used by CI
fg-portable: fg.c
	$(CC) -std=c11 -O3 -Wall -Wextra -o fg $<

selftest: fg
	./fg --selftest

clean:
	rm -f fg

.PHONY: selftest clean fg-portable
