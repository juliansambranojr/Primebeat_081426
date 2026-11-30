#!/bin/sh
# Fake primes held to floor(x) at every power of the given bases; real primes below 2^10.
for S in 2 2,3 2,3,5 2,3,5,7; do
  python3 -I fake_exact.py 20 smooth $S 0 10
  python3 -I fake_exact.py 20 top $S 1 10
  python3 -I fake_exact.py 20 bottom $S -1 10
done
for al in 0.25 0.1 -0.02 -0.25; do
  python3 -I fake_exact.py 20 tilt 2 $al 10
  python3 -I fake_exact.py 20 tilt 2,3 $al 10
done
python3 -I fake_exact.py 22 smooth 2 0 10
python3 -I fake_exact.py 22 smooth 2,3,5,7 0 10
