#!/bin/sh
# TuringRun600 on the Mac: dependencies with lake's own parallelism, then each TuringRun module alone.
cd /Users/juliansambrano/GitHub/Primebeat_081426/lean_stage3 || exit 1
L=$1; mkdir -p "$L"
t0=$(date +%s)
s=$(date +%s); lake build Stage3.TuringRunEM Stage3.StirlingSeriesPhase Stage3.TuringRunTheta Stage3.TuringSlope Stage3.SignData > "$L/deps.log" 2>&1
e=$?; echo "deps $( [ $e = 0 ] && echo ok || echo FAIL $e ) $(( $(date +%s) - s ))s"; [ $e = 0 ] || exit $e
OLD="TuringRunLog $(cd Stage3 && ls TuringRunPts*.lean | sed 's/\.lean$//' | sort -V | tr '\n' ' ') TuringRun"
NEW="TuringRun600Log $(cd Stage3 && ls TuringRun600Pts*.lean | sed 's/\.lean$//' | sort -V | tr '\n' ' ') TuringRun600"
for m in $OLD $NEW; do
  s=$(date +%s); timeout 3000 lake build "Stage3.$m" > "$L/$m.log" 2>&1; e=$?
  echo "$m $( [ $e = 0 ] && echo ok || echo FAIL $e ) $(( $(date +%s) - s ))s"
  [ $e = 0 ] || exit $e
done
echo "built in $(( $(date +%s) - t0 ))s"
