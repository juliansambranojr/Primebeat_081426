#!/bin/sh
# wait until no lake or lean process runs; prints the last sighting
while pgrep -f "lake|lean --" >/dev/null; do sleep 30; done
echo free
