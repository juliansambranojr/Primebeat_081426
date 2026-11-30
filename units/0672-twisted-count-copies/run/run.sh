#!/bin/sh
python3 -I twisted_copies.py twisted_copies.json
python3 -I twisted_summary.py twisted_copies.json twisted_summary.json
