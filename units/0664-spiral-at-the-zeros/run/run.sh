#!/bin/sh
python3 -I spiral.py pi_2pow.txt spiral.json
python3 -I spiral_family.py pi_2pow.txt ../../../imported/twin_count/zeros1.txt spiral_family.json
