> Source: session transcript, 2026-11-29

> Fix the exit code

> Can we fix it please

From `run/check.py`, the count of units failing `lab check` at each commit:

```
failing = [u for u in units
               if sh([sys.executable, "-m", "lab", "check", u], tree).returncode != 0]
```
