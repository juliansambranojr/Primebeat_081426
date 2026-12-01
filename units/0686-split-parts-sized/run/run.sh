#!/bin/sh
# The split of the integers up to x = 2^r by largest prime factor, on the real primes, rows 10 to 28.
# The smooth count is computed by a separate sieve up to row 24, and the identity is checked there as integers.
python3 -I hyper.py 28 24
