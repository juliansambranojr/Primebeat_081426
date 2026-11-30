#!/bin/sh
# Fake prime systems with exactly 2^(r-1) integers in every dyadic row; four placements, and the smooth one at three grids.
python3 -I fake_dyadic.py 16 30 top
python3 -I fake_dyadic.py 16 30 bottom
python3 -I fake_dyadic.py 16 30 swing3
python3 -I fake_dyadic.py 8 26 smooth
python3 -I fake_dyadic.py 16 26 smooth
python3 -I fake_dyadic.py 32 26 smooth
