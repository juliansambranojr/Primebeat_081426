# Constants this unit cites from the literature, with their sources, and the one-variable share cap they imply.
# Pritsker, Canad. J. Math. 57 (2005), arXiv 1307.5361: 0.4213 < t_Z([0,1]) < 0.4232.
# Borwein-Pritsker, Constr. Approx. 30 (2009), arXiv 1307.5456, Proposition 1.3: t_Z(E_1 x ... x E_d) <= min_j t_Z(E_j).
# Kitaoka, Arithmetic of Quadratic Forms, Theorem 7.1.1, as cited by Coulangeon (BIRS 2011 slides): if one lattice has
# rank below 43 (sources differ: "< 43" or "<= 43"), every minimal vector of L (x) M is a pure tensor and
# min(L (x) M) = min L * min M. The one-variable lattice here has rank n + 1, so n + 1 <= 42 is covered by both readings.
import sys, json, math
t_lower, t_upper = 0.4213, 0.4232
out = {"tZ01_lower": t_lower, "tZ01_upper": t_upper,
       "share_cap_one_variable": round(-math.log(t_lower), 4),
       "kitaoka_rank_bound": 43, "largest_n_covered": 41}
print(json.dumps(out))
json.dump(out, open(sys.argv[1], "w"), indent=1)
