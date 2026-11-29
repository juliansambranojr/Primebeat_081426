"""Allow `python3 -m lab` as an alternative to the installed `lab` command."""
from .cli import main

raise SystemExit(main())
