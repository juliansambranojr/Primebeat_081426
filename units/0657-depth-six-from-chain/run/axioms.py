"""Build a Lean target of the combined kernel, then check its files one by one and read the axioms.

argv: <out stem> <lake target> <file.lean>...  Writes <out stem>.json beside this script.
"""
import hashlib, json, os, re, subprocess, sys, time

KERNEL = os.path.normpath(os.path.join(os.getcwd(), "../../../analysis/2026-11-28/lean_rh"))
stem, target, files = sys.argv[1], sys.argv[2], sys.argv[3:]

t0 = time.time()
b = subprocess.run(["lake", "build", target], cwd=KERNEL, capture_output=True, text=True)
build_s = time.time() - t0
print(b.stdout[-2000:], b.stderr[-2000:])
m = re.search(r"Build completed successfully \((\d+) jobs\)", b.stdout)
out = {"target": target, "build_exit": b.returncode, "build_jobs": int(m.group(1)) if m else None,
       "build_seconds": round(build_s, 1), "files": {}, "theorems": {}}
for f in files:
    src = open(os.path.join(KERNEL, f), "rb").read()
    r = subprocess.run(["lake", "env", "lean", f], cwd=KERNEL, capture_output=True, text=True)
    print(r.stdout, r.stderr)
    text = src.decode()
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)  # block comments and docstrings
    code = "\n".join(l.split("--")[0] for l in code.splitlines())  # line comments
    out["files"][f] = {
        "sha256": hashlib.sha256(src).hexdigest(),
        "lean_exit": r.returncode,
        "errors": r.stdout.count(": error"),
        "sorry_in_source": len(re.findall(r"\bsorry\b", code)),
        "calls_IsPolar_landau": code.count("h_polar.landau") + code.count("IsPolar.landau h"),
        "calls_table_landau_extend": code.count("TableLandauLemma.landau_extend"),
        "calls_TablePolar_landau": code.count("TablePolar.landau h_polar"),
        "calls_criterion": code.count("LFunction_ne_zero_of_primeRemainder_le ("),
        "calls_New_grh": len(re.findall(r"New\.grh\b", code)),
        "calls_main_inequality": code.count("D.primeRemainder_le"),
        "calls_rh_proof_pnt": code.count("eventually_abs_primeRemainder_le hd"),
        "calls_rh_proof_one_sided": len(re.findall(r"eventually_primeRemainder_le_mul_rpow\b", code)),
        "calls_nonvanishing_rows_prime": code.count("TableCriterion.nonvanishing_of_rows'"),
        "calls_rh_of_far_rows": code.count("TableFarRows.rh_of_far_rows"),
        "calls_rh_of_principal": code.count("TablePrincipal.rh_of_principal"),
        "calls_rh_proof_entireL_bound": len(re.findall(r"eventually_norm_logDeriv_entireL_le\b", code)),
        "calls_rh_proof_logDerivMean_bound": len(re.findall(r"eventually_norm_logDerivMean_div_le\b", code)),
        "calls_pnt_ZetaZeroFree": len(re.findall(r"\bZetaZeroFree\b", code)),
        "calls_pnt_LogDerivZetaBoundedAndHolo": len(re.findall(r"\bLogDerivZetaBoundedAndHolo\b", code)),
        "calls_pnt_ZetaNoZerosInBox": len(re.findall(r"\bZetaNoZerosInBox\b", code)),
        "calls_pnt_vertical_lines": len(re.findall(r"dlog_riemannZeta_bdd_on_vertical_lines_generalized\b", code)),
        "calls_MediumPNT": len(re.findall(r"\bMediumPNT\b(?!\.)", code.replace("PrimeNumberTheoremAnd.MediumPNT", ""))),
        "calls_LFunctionTrivChar_eq_mul_riemannZeta": code.count("LFunctionTrivChar_eq_mul_riemannZeta"),
        "calls_mathlib_product": len(re.findall(r"norm_LSeries_product_ge_one\b", code)),
        "calls_table_product": code.count("TableRegion.product_ge_one χ"),
        "calls_table_region": code.count("TableRegion.Copy.region"),
        "calls_principal_bound": code.count("TableZeta.principal_bound q"),
        "calls_exp_LSeries_w": len(re.findall(r"exp_LSeries_w\b", code)),
        "calls_table_far_rows": code.count("TableClose.far_rows d q"),
        "calls_cells_of_rows": code.count("(cells_of_rows D"),
        "calls_rows_of_cells": code.count("rows_of_cells D (cells_of_rows"),
        "calls_rows_limit_from_far_rows": code.count("(tendsto_of_rows (TableClose.far_rows"),
        "calls_table_near_rh_of_far_rows": code.count("TableNear.rh_of_far_rows"),
        "calls_cell_ne_zero_of_RH": code.count("TableRoute.cell_ne_zero_of_RH"),
        "calls_rh_through_depth_six": code.count("TableCells.rh_through_depth_six"),
    }
    for name, ax in re.findall(r"^'(.*)' depends on axioms: \[([^\]]*)\]", r.stdout, flags=re.M):
        axs = [a.strip() for a in ax.split(",")]
        out["theorems"][name] = {"axioms": axs, "count": len(axs), "sorryAx": int("sorryAx" in axs),
                                 "standard_only": int(set(axs) == {"propext", "Classical.choice", "Quot.sound"})}
json.dump(out, open(stem + ".json", "w"), indent=2)
print(json.dumps(out, indent=2))
sys.exit(0 if b.returncode == 0 and all(v["lean_exit"] == 0 for v in out["files"].values()) else 1)
