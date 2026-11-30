#!/bin/sh
# Binary refinement: fake primes held to floor(x) at 2^(r-1) + m*2^(r-1-j) inside every row r, for j = 0..5.
# Real primes below 2^10. Policies: smooth (li density), top (primes pushed to each interval's top), bottom.
for j in 0 1 2 3 4 5; do
  python3 -I fake_exact.py 20 smooth sub:$j 0 10
  python3 -I fake_exact.py 20 top sub:$j 1 10
  python3 -I fake_exact.py 20 bottom sub:$j -1 10
done
