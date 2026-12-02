> Source: session transcript, 2026-11-28

Corner-cloud's question 7 asked where to run the fast parity route on rows 81 to 93. Julian answered:

> C

Asked whether to log the finished run as a unit:

> Nice log it

From `run/read.py`, the parity comparison:

```
       "rows_match_list": sum(rows[m]["par"] == pi[m] % 2 for m in listed),
```
