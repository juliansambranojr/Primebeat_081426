#!/bin/sh
Z=../../../imported/twin_count/zeros1.txt
python3 -I far_from_zeros.py $Z far_from_zeros.json
python3 -I identity_in_rows.py $Z identity_in_rows.json
