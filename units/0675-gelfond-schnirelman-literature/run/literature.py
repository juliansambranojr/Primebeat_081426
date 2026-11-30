# Constants this unit cites, with their sources.
# Pritsker, "Small polynomials with integer coefficients" (2005), Theorem 3.1, as cited by Bazzanella-Sanna (arXiv
#   2604.15157, 2026): the limit C of (1/N) log(1/m_N) over integer polynomials of degree < N on [0,1] lies between
#   0.85992 and 0.86441, so the one-variable Gelfond-Shnirelman-Nair method gives at most psi(N) > 0.85992 N.
# Pritsker, Canad. J. Math. 57 (2005), Corollary 1.2: one fixed weight gives int_1^x psi >= 0.99035 x^2/2;
#   Proposition 1.3: every fixed weight gives B(w) < 1; Problem 1.4: whether sup over weights of B(w) is 1 (open).
# Bazzanella-Sanna (2026), Theorem 1.4: minimal-integral polynomials with a factor of degree share 5/6.
import sys, json
out = {"one_variable_ceiling": 0.85992, "C_upper": 0.86441, "weighted_best_fixed": 0.99035,
       "factor_share_2026": round(5 / 6, 4), "factor_share_conjectural": 0.938}
print(json.dumps(out)); json.dump(out, open(sys.argv[1], "w"), indent=1)
