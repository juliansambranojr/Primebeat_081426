#!/bin/sh
# Build the Census25 closure one module at a time, in import order: one Lean process at a time.
# Usage: census25_build_seq.sh [start]. On a failure: patch #guard_msgs axiom pins that changed only within the three
# standard axioms (census25_fix_guards.py), retry once, else stop with the log.
cd "$(dirname "$0")"
start=${1:-1}; n=0
while IFS= read -r m || [ -n "$m" ]; do
  n=$((n+1)); [ "$n" -lt "$start" ] && continue
  if lake build "$m" > census25_one.log 2>&1; then echo "ok $n $m"; continue; fi
  python3 -I census25_fix_guards.py census25_one.log . census25_guard_patches.json
  if lake build "$m" > census25_one.log 2>&1; then echo "ok $n $m (axiom pins patched)"; continue; fi
  echo "FAIL $n $m"; cat census25_one.log; exit 1
done < census25_order.txt
lake build Census25 > census25_one.log 2>&1; echo "final Census25 exit $?"; tail -5 census25_one.log
