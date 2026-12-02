# OEIS form fields, for Julian to go over

Fields marked MECHANICAL copy the pattern of A376682, the sibling entry, or come straight out of `check.py`.
Fields marked YOURS hold the facts in plain words. The OEIS rule says you write those sentences
yourself, so the facts are there to write from.

## Name (MECHANICAL: A376682's name with the seed swapped)

Array read by antidiagonals downward where A(n,k) is the n-th term of the k-th differences of the number of primes between consecutive powers of 2 (A036378).

## Data (MECHANICAL: `data_66.txt`)

1, 1, 0, 2, 1, 1, 2, 0, -1, -2, 5, 3, 3, 4, 6, 7, 2, -1, -4, -8, -14, 13, 6, 4, 5, 9, 17, 31, 23, 10, 4, 0, -5, -14, -31, -62, 43, 20, 10, 6, 6, 11, 25, 56, 118, 75, 32, 12, 2, -4, -10, -21, -46, -102, -220, 137, 62, 30, 18, 16, 20, 30, 51, 97, 199, 419

## Offset (MECHANICAL)

0,4

## Comments (YOURS)

1. A376682's own comment is "Row k is the k-th differences of the noncomposite numbers." Yours is the
   same sentence with "the number of primes between consecutive powers of 2" in place of "the noncomposite numbers".
2. The zeros, if you want them in. Among all entries with k >= 1 and n + k <= 91, exactly four are 0:
   A(0,1), A(2,1), A(4,3) and A(13,6). That covers 4186 entries. This is a computation from the b-file
   of A007053, which goes to 2^92. Write it as a computation. Only rows up to 25 are proved with no
   assumption, and that proof is not on the OEIS.

## Formula (MECHANICAL: A376682's formula with the seed swapped)

A(n,k) = Sum_{j=0..k} (-1)^(k-j) binomial(k,j) A036378(n+j).

In plain words: each entry is a signed mix of k+1 neighbouring counts, weighted by row k of Pascal's
triangle. For example, A(4,3) = -5 + 3*7 - 3*13 + 23 = 0.

## Example (MECHANICAL: the layout A376682 uses)

Array begins:
        n=0:  n=1:  n=2:  n=3:  n=4:  n=5:  n=6:  n=7:
  k=0:    1     1     2     2     5     7    13    23
  k=1:    0     1     0     3     2     6    10
  k=2:    1    -1     3    -1     4     4
  k=3:   -2     4    -4     5     0
  k=4:    6    -8     9    -5
  k=5:  -14    17   -14
  k=6:   31   -31
  k=7:  -62

Triangle begins:
   1
   1,  0
   2,  1,  1
   2,  0, -1, -2
   5,  3,  3,  4,  6
   7,  2, -1, -4, -8, -14
  13,  6,  4,  5,  9, 17,  31
  23, 10,  4,  0, -5, -14, -31, -62

## Crossrefs (MECHANICAL)

Row k=0 is A036378, the first differences of A007053.
The version for prime(n) is A095195; for the noncomposite numbers, A376682.
For composite numbers we have A377033; squarefree A377038; nonsquarefree A377046; prime powers A377051.
A version for partitions is A175804; strict partitions A378622.
Cf. A182095, A223853, A223900.

## Keywords (MECHANICAL)

sign,tabl

## Links (after the A-number is assigned)

The b-file `b_new.txt`, terms 0..4277. Upload it once the entry has its number.

## Program (optional; run through Sage's PARI on 2026-11-28, first 120 terms equal the b-file)

(PARI) a(n) = primepi(2^(n+1)) - primepi(2^n);
T(n,k) = sum(j=0, k, (-1)^(k-j)*binomial(k,j)*a(n+j));

Line 1: the number of primes between 2^n and 2^(n+1). Line 2: the formula above, typed in.

## Author

Your name. Never Claude, by the OEIS rule.
