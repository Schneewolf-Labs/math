CFLAGS=-O2 -march=native -Wall
wowii_check: wowii_check.c
	gcc $(CFLAGS) -o wowii_check wowii_check.c
# Same source; built under a separate name so it can be rebuilt while
# wowii_check is in use. Use with --stream for line-by-line drivers.
wowii_check_stream: wowii_check.c
	gcc $(CFLAGS) -o wowii_check_stream wowii_check.c
clean:
	rm -f wowii_check wowii_check_stream
