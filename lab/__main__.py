"""Allow `python3 -m lab` as an alternative to the installed `lab` command.

main() returns the subcommand's exit code (0 clean, 1 finding, 2 unusable); it is
raised as SystemExit so `python3 -m lab check <unit>` fails a gate the way the
installed `lab` command does. It was discarded before 2026-11-29, so every
`python3 -m lab ...` exited 0."""
from .cli import main

raise SystemExit(main())
