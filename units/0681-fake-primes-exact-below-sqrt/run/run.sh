#!/bin/sh
# Exact integer counts at points spaced s = max(1, 2^(floor(r/2) - k)) inside row r: finer than the square root for k >= 1.
# Real primes below 2^10. Args: R policy k r0 [shift].
python3 -I fake_fine.py 20 real 0 20
for k in 0 1 2 3; do
  for p in top bottom smooth; do python3 -I fake_fine.py 20 $p $k 10; done
done
for k in 0 1; do
  for sh in 0 0.5 0.99; do python3 -I fake_fine.py 20 nudge $k 10 $sh; done
  for sh in 0.02 0.1 0.5 -0.1 -0.5; do python3 -I fake_fine.py 20 drift $k 10 $sh; done
done
