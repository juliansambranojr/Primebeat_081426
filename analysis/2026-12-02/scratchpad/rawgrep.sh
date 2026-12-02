#!/bin/bash
# usage: rawgrep.sh PATTERN [after-lines]
M=/Users/juliansambrano/GitHub/Primebeat_081426/lean_stage3/.lake/packages/mathlib/Mathlib
grep -rn -A"${2:-3}" "$1" $M --include='*.lean' | sed "s|$M/||" | head -40
