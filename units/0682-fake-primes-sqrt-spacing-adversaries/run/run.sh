#!/bin/sh
# Exact integer counts at points 2^floor(r/2) apart inside row r (k = 0); real primes below 2^10.
# 1. Drift grid to row 24: every smooth point moved the share a toward its window's top (a > 0) or bottom (a < 0).
printf "%s\n" 0.005 0.01 0.02 0.03 0.05 0.07 -0.005 -0.01 -0.02 -0.03 -0.05 -0.07 | xargs -P4 -I{} python3 -I fake_win.py 24 drift 0 10 {}
# 2. Window probe to row 20: the forced prime count of every window, smooth and two drifts.
python3 -I fake_win.py 20 smooth 0 10; python3 -I fake_win.py 20 drift 0 10 0.05; python3 -I fake_win.py 20 drift 0 10 0.1
python3 -I winstats.py
# 3. Greedy adversaries, push up (1) and down (-1): one push per row (adversary.py), one push per window (adv_win.py).
printf "16 1\n16 -1\n20 1\n20 -1\n22 1\n22 -1\n" | xargs -P4 -L1 sh -c 'python3 -I adversary.py $0 $1 0 10'
printf "16 1\n16 -1\n20 1\n20 -1\n22 1\n22 -1\n" | xargs -P4 -L1 sh -c 'python3 -I adv_win.py $0 $1 0 10'
