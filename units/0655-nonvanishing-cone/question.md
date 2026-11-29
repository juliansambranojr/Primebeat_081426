> Source: session transcript, 2026-11-29

After B11 (unit 0654), the reachability trace showed Mathlib's nonvanishing on `re s ≥ 1` still inside the closing theorem's chain. The answer counted what depends on it and asked:

> I can also log the 181-constant measurement as a unit. Do you want that?

Julian said:

> Yes and yes

The count, as `ConeCheck.lean` runs it:

```
  for t in targets do
    let mut users : Array Name := #[]
    for n in s.toList do
      if let some ci := env.find? n then
        if ci.getUsedConstantsAsSet.contains t then users := users.push n
    logInfo m!"{t} used directly by {users.size}: {users}"
```
