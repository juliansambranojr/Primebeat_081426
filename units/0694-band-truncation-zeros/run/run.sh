#!/bin/sh
# Bands 1 to 8: the bare truncation, the truncation with its first rounding term, and the size at the extrema.
# Bands 9 to 12 are blind under the draft prereg sediment_bands_v1 and are not computed.
python3 -I band.py 8
python3 -I band.py 8 c0
python3 -I extrema.py 8
