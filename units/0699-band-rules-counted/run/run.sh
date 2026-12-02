#!/bin/sh
# Bands 1 to 8. The rules counted against the zeros of zeta: the sine-sum rule and the extrema (aligned.py),
# the extrema plus the two band ends with a mask near the two 0/0 points of c0 (ends.py), and without it (ends_nomask.py).
# aligned.py reads the bare sine sum in bands 1 to 8; bands 9 to 12 are blind and are not computed.
python3 -I aligned.py 8
python3 -I ends.py 8
python3 -I ends_nomask.py 8
