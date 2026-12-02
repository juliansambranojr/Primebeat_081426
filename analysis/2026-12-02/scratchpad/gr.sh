#!/bin/bash
# usage: gr.sh pattern [path-under-Mathlib]  plain grep in Mathlib
M=/Users/juliansambrano/GitHub/Primebeat_081426/lean_stage3/.lake/packages/mathlib/Mathlib
grep -rn -- "$1" $M/${2:-} --include='*.lean' | sed "s|$M/||" | head -${3:-8}
