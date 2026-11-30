> Source: session transcript, 2026-11-29

After the pattern scan, Julian said:

> So if we can find the pattern under the pattern that constrains the deep zero we might be able to show it's the only one.

Julian read the binomial argument from a video transcript, and said:

> So if we can put a ceiling on the pattern, then we can prove it's the only one.

and then:

> Yes but they said it's another type of sieve and that exactly what our table is because it's counting the sieve of erasthones

On logging:

> Shoud we log a unit?

and, to the proposed motivation unit:

> Yes

From `lean/DeepZeroBand.lean`:

```
theorem composite_cell_20_6 : tableFrom compRow 20 6 = 8192 := by decide
```
