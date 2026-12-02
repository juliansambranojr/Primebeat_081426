---
id: 0692
date: 2026-12-01
type: run
title: "CM Taylor coefficients of the lemniscate: the Hurwitz numbers carry the inert primes at about half their size, and the sigma function has the smaller size and little of the divisibility"
refs: [none]
supersedes: []
follows: 0685
context: an agent read the source of the main inequality of Alpoge's proof and reported that its vectors come from Taylor coefficients of a CM theta function, sized by a factorial and divisible at the non-split primes; this run tests the one-variable shadow of that on real numbers for the field of Gaussian integers; exploratory, one field, two objects I chose, no prereg, no verdict; it tests Alpoge's mechanism and touches no table object
sealed: false
---

**Question.** For the lemniscate, where the inert primes are those that are `3` mod `4`, how does the size of a Taylor coefficient compare with the power of the inert primes that divides it?

**What ran.** `run/hurwitz.py` and `run/sigma.py` through `run/run.sh` and `lab run`. The first computes the Hurwitz numbers from the Laurent coefficients of the Weierstrass function with `g2 = 4`, `g3 = 0`, as exact fractions. The second computes the Taylor coefficients of the sigma function of the same lattice. For each coefficient of order `a` the scripts take the logarithm of its numerator, the logarithm of the part made of primes `3` mod `4`, and a prediction: the sum over those primes and over odd `e` of `⌊a/p^e⌋·log p`. The prediction is mine; it drops the weight term and the ramified prime of the source's sum.

**The Hurwitz numbers.** At order `hurwitz_N120.20.a` 78 the inert part reads `hurwitz_N120.20.div_inert` 117.16 against a predicted `hurwitz_N120.20.pred_inert` 117.16. At order `hurwitz_N120.2.a` 6 it reads `hurwitz_N120.2.div_inert` 1.099 against `hurwitz_N120.2.pred_inert` 2.197, so the prediction fails there. At order `hurwitz_N120.40.a` 158 it reads `hurwitz_N120.40.div_inert` 294.589 against `hurwitz_N120.40.pred_inert` 288.6, above the prediction. At order `hurwitz_N120.120.a` 478 it reads `hurwitz_N120.120.div_inert` 1128.291 against `hurwitz_N120.120.pred_inert` 1132.635, and the numerator's logarithm is `hurwitz_N120.120.log_num` 2046.436. The power of `3` there is `hurwitz_N120.120.v3` 177.

**The sigma function.** Every coefficient is an integer. At order `sigma_N150.150.a` 601 the logarithm of the size is `sigma_N150.150.log_size` 1387.497, the inert part is `sigma_N150.150.div_inert` 124.852, and the prediction is `sigma_N150.150.pred_inert` 1484.513. The size is below the prediction, so that divisibility cannot hold for the sigma function. The power of `3` is `sigma_N150.150.v3` 75.

**What it shows.** The Hurwitz numbers carry the inert primes close to the predicted power, and their size is larger than that part. The sigma function is smaller and carries far less. Neither of these two one-variable objects has both the size and the divisibility. Nothing here shows that either is the object of the proof.

**Misreports, corrected here.** My first report said the match was exact at every printed order up to `78`; it fails at order `6`. It said "within one percent" for a match that holds at order `478` only. It said the size is "about twice" the inert part; the ratio of the two numbers at order `478` is the quotient of `2046.436` by `1128.291`.

What remains: nothing is planned on this line. Julian's target is the band margin of unit 0691.
