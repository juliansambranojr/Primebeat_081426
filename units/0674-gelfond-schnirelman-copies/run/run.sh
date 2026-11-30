#!/bin/sh
python3 -I denom.py denom.json
sage -python gs_exact.py gs_exact.json
python3 -I literature.py literature.json
