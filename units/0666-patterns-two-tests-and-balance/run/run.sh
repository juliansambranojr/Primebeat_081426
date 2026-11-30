#!/bin/sh
python3 -I pattern_tests.py pi_2pow.txt pattern_tests.json
python3 -I late_zero.py pi_2pow.txt late_zero.json
python3 -I balance.py pi_2pow.txt balance.json
python3 -I leads.py pi_2pow.txt leads.json
