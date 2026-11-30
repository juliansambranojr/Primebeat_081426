"""The per-depth factors in the band's price and the depth thresholds they set. Exploratory arithmetic.
Main term: one backward step halves it (factor 1/2). The shape-free ceiling (lean/RelativeGate.lean,
EhighRel): a relative error rho at each window value gives rho * 2^r * (3/2)^n, so against the halving the
price loses 3 per depth (the 3^(d+1) in lean/Interpolant.lean::tableFrom_ne_zero_of_relErr_liRow). The
square-root ceiling (lean/Nonvanishing.lean, Ehigh): (log2 r / 8 pi) 2^(r/2) (1 + 2^(-1/2))^n, a loss of
2(1 + 2^(-1/2)) per depth against the halving, paid by a gain of 2^(1/2) per row. The first zero's exact
factor |1 - 2^(-rho1)| in place of the worst one. The window condition hw of the gate:
2 d <= log 2 (r - d - 1). Under RH the error at row m is about 2^(m/2), so a relative rho must cover the
window's bottom row r - d - 1: rho ~ 2^(-(r-d)/2), and rho < 3^-(d+1) needs r > (1 + 2 log2 3) d.
Slopes are r/d where the error's ceiling meets the main term, constants and logarithms dropped."""
import json
from math import log, log2
from mpmath import zetazero, mpf

worst = 1 + 2 ** -0.5
rho = zetazero(1); g1 = float(abs(1 - mpf(2) ** (-rho)))
out = {
  "loss_per_depth_relative": 3.0,
  "loss_per_depth_sqrt": round(2 * worst, 4),
  "loss_per_depth_gamma1": round(2 * g1, 4),
  "slope_relative_under_rh": round(1 + 2 * log2(3), 3),
  "slope_sqrt": round(2 * log2(2 * worst), 3),
  "slope_gamma1": round(2 * log2(2 * g1), 3),
  "slope_hw": round(1 + 2 / log(2), 3),
  "slope_band_toinfinity": 6,
  "frontier_slope_unit0643_row92": round(1 / 0.3478, 3),
}
json.dump(out, open("price.json", "w"), indent=1); print(json.dumps(out))
