#!/bin/sh
# The Mac copy of runrows.sh: 12 threads (the Mac's performance cores), and the wall time taken by
# python, since macOS date has no %N. Otherwise the same: appends
# "m S S4 par tA tB1 tB2 tR | list c L wall" lines to the log named by $LOG (default rows.log).
P=../../../units/0641-corner-residues/run/pi_2pow.txt   # run from this folder
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-12}
LOG=${LOG:-rows.log}
m=$1
while [ $m -le $2 ]; do
  lc=$(python3 -c "print(round(0.29*$m))"); lL=$(python3 -c "print(round(0.415*$m))")
  t0=$(python3 -c "import time;print(time.time())"); f=$(./fast4 $m $lc $lL); t1=$(python3 -c "import time;print(time.time())")
  tp=$(python3 -c "print($(sed -n "$((m+1))p" $P)%2)" 2>/dev/null)
  echo "$f | list=$tp c=2^$lc L=2^$lL wall=$(python3 -c "print(round($t1-$t0,1))")" >> $LOG
  tail -1 $LOG
  m=$((m+1))
done
