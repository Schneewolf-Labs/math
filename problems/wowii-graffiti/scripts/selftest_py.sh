#!/bin/sh
set -eu
# Works from the repository root or any other directory; suppress bytecode files.
exec python3 -B "$(dirname "$0")/selftest_py.py"
