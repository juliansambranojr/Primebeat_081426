# OEIS submission: the difference table of A036378, 2026-11-28

Exploratory working notes, and no unit yet. The OEIS rule (https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions)
says not to use AI to write the full text of comments. So this file gives facts and checked data.
Julian writes the name and the comments in his own words.

## What changed since the August draft (`results/oeis_A036378_difftable_draft.txt`, commit 5a2ee379)

1. **The order of the terms was wrong for its own name.** The old draft read cells by r + d. In the
   genre's (n, k) indexing, that is n + 2k = const. Its rows had lengths 1, 1, 2, 2, 3, 3, ..., and that
   does not fit keyword `tabl`. The genre reads by n + k = const (A376682's data shows it:
   1, 2, 1, 3, 1, 0, ...). In that order, antidiagonal s is row r = s + 1 of our table, read from
   depth 0 up.
2. **More rows.** The old draft used rows up to 62. The π list now goes to 2^92. It matches the
   OEIS b-file of A007053 on all 93 values.
3. **The second offset number is 4.** The old draft had 3.
4. **A182095 is off by one from the complement.** It counts composites strictly between 2^n and
   2^(n+1). Our block (2^n, 2^(n+1)] holds 2^n − A036378(n) non-primes. That is A182095(n) + 1 for n ≥ 1.

## Mechanical fields (data, checked)

- Convention: D(n,k) is the n-th term (n ≥ 0) of the k-th forward differences of A036378. The
  definition is D(n,0) = A036378(n) and D(n,k) = D(n+1,k−1) − D(n,k−1).
- Reading order: D(s,0), D(s−1,1), ..., D(0,s) for s = 0, 1, 2, ...
- Link to this repo's table: D(n,k) = A(n+k+1, k).
- Data, the first 66 terms (11 full antidiagonals, 253 characters): `data_66.txt`
- b-file: `b_new.txt`, 4278 terms (antidiagonals 0 to 91), indexed from 0.
- Offset: 0,4. Keywords: sign, tabl.
- No match in the OEIS today. A search for the first 21 new terms returned nothing, and so did a search
  for the old draft's first 16. A control search for A036378's own terms found A036378.

## How the data were checked

- `check.py` rebuilds the array from `pi_2pow.txt`, the list of π(2^m) for m = 0..92. Run it with:
  `python3 -I check.py pi_2pow.txt ../../../b007053.txt ../../../results/oeis_A036378_difftable_terms.txt b_new.txt`
- `pi_2pow.txt` equals the OEIS b-file of A007053 on all 93 values.
- An independent sieve to 2^25 gives the first 325 terms. They equal the b-file's first 325.

## Facts for the comments (each one checked; the wording is Julian's)

- **Zeros.** Among the 4186 terms with k ≥ 1 and n + k ≤ 91, exactly four are 0: D(0,1), D(2,1), D(4,3)
  and D(13,6). In this repo's (r,d) notation they are (2,1), (4,1), (8,3) and (20,6). There is no zero at
  k = 0.
- **Proof status, from this repo.** Unit 0623 has a Lean proof, with no assumption, that rows 1 to 25 hold
  only the four zeros. Past row 25, the capstone outside the open corner assumes RH and the π list on
  rows 26 to 92. No theorem covers the corner (depth ≥ 17, row ≥ 93). The count to row 92 is a computation
  from A007053's b-file.
- **Formula, provable in one line:** D(n,k) = Sum_{j=0..k} (−1)^(k−j) binomial(k,j) A036378(n+j).
- **At a zero:** D(n,k) = 0 exactly when D(n+1,k−1) = D(n,k−1).
- **Non-prime complement:** the same differences of 2^n − A036378(n) equal 2^n there. At the four zeros,
  those values are 1, 4, 16 and 8192.
- **Parity past the list (unit 0626):** π(2^93) is odd, from the fast route. It is not needed for the entry.

## Cross-references (each name read from the OEIS on 2026-11-28)

- A036378 (the seed) and A007053 (π(2^n)).
- A095195: the same recurrence seeded with prime(n), triangle read by rows.
- The same genre on other sequences: A376682 (noncomposites), A377033 (composites), A377038 (squarefree),
  A377046 (nonsquarefree), A377051 (prime powers), A175804 (partitions), A378622 (strict partitions).
- A182095 (composites strictly between powers of 2; see change 4).
- A223853 and A223900 (the li estimate of A036378, and its residual).
