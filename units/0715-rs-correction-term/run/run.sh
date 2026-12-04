#!/bin/sh
# the run is the build of the ten scratch files in order; the record is its log
# (RSMellin, RSTotal, RSFinal are built by unit 0714's run)
cd ../../../lean_stage3 || exit 1
D=$(cd ../analysis/2026-12-03/scratchpad && pwd)
mkdir -p "$D/olean"
for f in RSCLine RSCMordell RSCZeta RSCRect RSCCancel RSCSaddle RSCMoment RSCSecond RSCPhase RSCFinal2; do
  echo "=== $f"
  lake env sh -c "LEAN_PATH=\$LEAN_PATH:$D/olean lean --root=$D -o $D/olean/$f.olean $D/$f.lean" 2>&1 \
    | grep -E "error|depends on axioms|declaration uses"
done
