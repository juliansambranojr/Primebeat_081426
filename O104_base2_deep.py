"""O104 — base 2's edge excess on its own, on depths never counted on the true zeros (prereg to come; see
notes/2026-11-28-deep-engine-scope.md). EXPLORATORY until a prereg is locked and run.

The deep engine. For a base-2 edge cell (r, d) with q = r - d >= 2, a zero's explicit-formula term is exactly
    term = -2 * integral_0^inf exp(phi(z - u)) du,   phi(y) = r y + (d+1) log(1 - e^-y) - log y,   z = rho log 2,
and its endpoint expansion to third order is
    term ~ -2 e^phi(z) [1/A + B/A^3 + 3 B^2/A^5 - C/A^4],   A, B, C = phi'(z), phi''(z), phi'''(z),
computed in logarithms, each cell over its scale 2^(r/2) (1 + 2^(-1/2))^d. The null turns each zero's term in every
cell by one phase shared by all cells; it is accumulated chunk by chunk of zeros, so no cells x zeros matrix is held.
Outputs by guarded_write."""
import json, math, sys, os, hashlib, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from utilities.resultsguard import guarded_write
L2 = math.log(2); LG = math.log(1 + 2 ** -0.5)
ZEROS = 'imported/odlyzko/zeros6'; ZEROS_SHA = '2ef7b752c2f17405222e670a61098250c8e4e09047f823f41e2b41a7b378e7c6'
def edges(qs, d0, d1):
    cells = np.array([(d + q, d) for q in qs for d in range(d0, d1 + 1)], dtype=np.int64)
    return cells[:, 0].astype(np.float64), cells[:, 1].astype(np.float64)
def closed_terms(h, r, d):
    """complex128 terms, cells x zeros, each cell over its scale."""
    z = (0.5 + 1j * np.asarray(h, dtype=np.float64)) * L2
    e = np.exp(-z); om = 1 - e
    Lz = np.log(om); c1 = e / om; c2 = e / om ** 2; c3 = e * (1 + e) / om ** 3
    lz = np.log(z); iz = 1 / z
    R = r[:, None]; Dp = (d + 1)[:, None]
    phi = R * z[None, :] + Dp * Lz[None, :] - lz[None, :] - (r * L2 / 2 + d * LG)[:, None]
    A = R + Dp * c1[None, :] - iz[None, :]
    B = -Dp * c2[None, :] + (iz ** 2)[None, :]
    C = Dp * c3[None, :] - 2 * (iz ** 3)[None, :]
    S = 1 / A + B / A ** 3 + 3 * B * B / A ** 5 - C / A ** 4
    return -2 * np.exp(phi) * S
def stream(h, r, d, ph=None, zchunk=1000, cblock=20000):
    """observed sums and squared sizes over the zeros (float64), and, if ph (zeros x draws, complex64) is given, the
    null sums cells x draws (float32)."""
    n = len(r); obs = np.zeros(n); sq = np.zeros(n)
    nv = None if ph is None else np.zeros((n, ph.shape[1]), dtype=np.float32)
    for c0 in range(0, n, cblock):
        cs = slice(c0, min(n, c0 + cblock))
        for k0 in range(0, len(h), zchunk):
            T = closed_terms(h[k0:k0 + zchunk], r[cs], d[cs])
            obs[cs] += T.real.sum(1); sq[cs] += (np.abs(T) ** 2).sum(1)
            if ph is not None: nv[cs] += (T.astype(np.complex64) @ ph[k0:k0 + zchunk]).real
    return obs, np.sqrt(sq / 2), nv
def shared_phases(K, ndraw, seed):
    return np.exp(1j * np.random.default_rng(seed).uniform(0, 2 * np.pi, (K, ndraw))).astype(np.complex64)
def rule(Oc, null):
    null = np.asarray(null); p = float((1 + (null >= Oc).sum()) / (1 + len(null)))
    return ("excess_real" if p <= 0.01 else ("consistent_with_chance" if p >= 0.10 else "ambiguous")), p
# ---- the locked run ---------------------------------------------------------------------------------------------
QS = (2, 3, 4, 6, 8, 12, 16, 24, 32); D0, D1, WIN = 601, 15000, 300; K = 10000; NDRAW = 1000; SEED = 20261202
THR = (0.02, 0.05, 0.1)
VALIDATION = 'results/O104_validation.json'
VALIDATION_SHA = '27abda49362420731365d6d3a0bab4b3fc2ae0c7f51aba20c5f95b1dd1c7c78c'
def main():
    t0 = time.time()
    sha = hashlib.sha256(open(ZEROS, 'rb').read()).hexdigest()
    vsha = hashlib.sha256(open(VALIDATION, 'rb').read()).hexdigest(); val = json.load(open(VALIDATION))
    h = np.loadtxt(ZEROS, max_rows=K)
    r, d = edges(QS, D0, D1); wid = ((d - D0) // WIN).astype(int); NW = int(wid.max()) + 1
    ph = shared_phases(K, NDRAW, SEED)
    obs, sig, nv = stream(h, r, d, ph)
    _, _, nv0 = stream(h, r, d, np.ones((K, 1), dtype=np.complex64))
    own = {str(t): int((np.abs(obs) < t * sig).sum()) for t in THR}
    null = {str(t): (np.abs(nv) < (t * sig)[:, None]).sum(0) for t in THR}
    zp = int((np.abs(nv0[:, 0]) < 0.05 * sig).sum())
    hit = np.abs(nv) < (0.05 * sig)[:, None]; ownhit = np.abs(obs) < 0.05 * sig
    Wn = np.array([hit[wid == w].sum(0) for w in range(NW)]); Wo = np.array([int(ownhit[wid == w].sum()) for w in range(NW)])
    cc = np.corrcoef(Wn)
    integrity = {"zeros_sha_ok": sha == ZEROS_SHA, "validation_sha_ok": vsha == VALIDATION_SHA,
                 "validation_classification_identical": bool(val["classification_identical_all_bands"]),
                 "zero_phase_count_005": zp, "observed_005": own["0.05"], "zero_phase_reproduces_observed": abs(zp - own["0.05"]) <= 2}
    ok = all(v for v in integrity.values() if isinstance(v, bool))
    label, p = rule(own["0.05"], null["0.05"])
    if not ok: label = "compromised"
    q = lambda x: {"mean": round(float(np.mean(x)), 2), "sd": round(float(np.std(x)), 2), "q05": float(np.quantile(x, 0.05)), "q95": float(np.quantile(x, 0.95))}
    out = {"schema_version": "1", "script": "O104_base2_deep.py", "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
           "params": {"K": K, "draws": NDRAW, "seed": SEED, "edges": QS, "depths": [D0, D1], "window": WIN, "thresholds": THR, "zeros": ZEROS},
           "integrity": integrity, "integrity_ok": ok,
           "summary": {"cells": len(r), "windows": NW, "primary": {"observed": own["0.05"], "null": q(null["0.05"]), "p": p},
                       "thresholds": {t: {"observed": own[t], "null": q(null[t]), "p": rule(own[t], null[t])[1]} for t in map(str, THR)},
                       "windows_observed_over_null_mean": [round(float(o / max(m, 1e-9)), 3) for o, m in zip(Wo, Wn.mean(1))],
                       "between_window_corr_mean": round(float((np.nansum(cc) - NW) / (NW * NW - NW)), 4),
                       "decision_rule_output": label},
           "meta": {"wall_s": round(time.time() - t0, 1)}}
    guarded_write(out, "results/O104_base2_deep.json")
    print(json.dumps(out["summary"]["primary"]), label)
if __name__ == "__main__":
    main()
