#!/bin/zsh
# wait until no lake or lean process runs, then run the given command from lean_stage3
cd /Users/juliansambrano/GitHub/Primebeat_081426/lean_stage3
until ! pgrep -x lake >/dev/null && ! pgrep -x lean >/dev/null; do sleep 3; done
"$@"
