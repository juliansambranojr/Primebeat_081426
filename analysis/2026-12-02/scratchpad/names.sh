#!/bin/bash
M=/Users/juliansambrano/GitHub/Primebeat_081426/lean_stage3/.lake/packages/mathlib/Mathlib
for n in "$@"; do
  echo "--- $n"
  grep -rn "theorem $n\b\|lemma $n\b\|def $n\b" $M --include='*.lean' | sed "s|$M/||" | head -3
done
