#!/bin/sh
python3 -I axioms.py b11 Twisted TableRegion.lean TableNear.lean TableClose.lean
python3 -I deps.py deps
