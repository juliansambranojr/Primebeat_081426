#!/bin/sh
# The aimed adversary at the square-root spacing (k = 0), real primes below 2^10. Target rows 14 to 22, two rows of
# lookahead, squeeze shares 0.55 to 0.8, up (1) and down (-1). Then the best gain per target row.
for Rt in 14 15 16 17 18 19 20 21 22; do for phi in 0.55 0.6 0.65 0.7 0.75 0.8; do for s in 1 -1; do echo "$((Rt+2)) $Rt 0 10 $phi $s"; done; done; done | xargs -P 8 -L 1 python3 -I aim2.py
python3 -I best.py
