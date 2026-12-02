#!/bin/sh
# Build the Census25 closure in import order, 8 modules per lake call (at most 8 Lean processes, memory bounded).
# A failed batch falls back to census25_build_seq.sh on that batch's first module, which stops at the failing module.
# Usage: census25_build_batch.sh [start]
cd "$(dirname "$0")"
start=${1:-1}; total=$(grep -c '' census25_order.txt); i=$start
while [ "$i" -le "$total" ]; do
  j=$((i+7)); [ "$j" -gt "$total" ] && j=$total
  mods=$(sed -n "${i},${j}p" census25_order.txt | tr '\n' ' ')
  if lake build $mods > census25_one.log 2>&1; then echo "ok $i-$j"; i=$((j+1)); continue; fi
  echo "batch $i-$j failed; one at a time from $i"
  ./census25_build_seq.sh "$i"; exit $?
done
lake build Census25 > census25_one.log 2>&1; echo "final Census25 exit $?"; tail -5 census25_one.log
