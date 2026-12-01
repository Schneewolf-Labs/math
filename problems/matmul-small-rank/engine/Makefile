CC = gcc
CFLAGS = -O3 -march=native -std=c11 -Wall -Wextra -Wpedantic

.PHONY: all check clean
all: fg
fg: fg.c
	$(CC) $(CFLAGS) $< -o $@ $(LDFLAGS)
check: fg
	./fg --selftest
clean:
	$(RM) fg fg-sanitize
