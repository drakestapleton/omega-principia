#!/usr/bin/env python3
"""
Analyze Spark 20-core BP+OSD and PyMatching circuit-level threshold benchmark CSVs.
Computes:
  - Threshold crossings p_th (pairwise + power-law scaling fit)
  - Pseudo-thresholds p_pseudo (p_L_qubit_per_cycle == p)
  - Effective error-suppression slope alpha in p_L ~ C * p^alpha
  - Exact physical-qubit reduction factors vs rotated surface codes at:
      (a) equal code distance d
      (b) equal measured logical error rate per logical qubit per cycle at p = 1e-3, 2e-3, 3e-3, 4e-3
  - X-memory vs Z-memory symmetry verification
Writes results/summary_metrics.json and prints formatted summary tables.
"""
import csv
import json
import math
import pathlib
import sys
import numpy as np


def load_csv(path: pathlib.Path):
    rows = []
    if not path.exists():
        return rows
    with path.open() as f:
        for r in csv.DictReader(f):
            for k in ["n_data", "n_total", "k", "d_code", "rounds", "shots", "block_errors", "obs_errors_sum", "dem_det", "dem_err"]:
                r[k] = int(r[k])
            for k in [
                "p_phys", "bp_conv_rate", "p_block", "p_block_ci95_lo", "p_block_ci95_hi",
                "p_block_per_cycle", "p_block_per_cycle_lo", "p_block_per_cycle_hi",
                "p_qubit_per_cycle", "p_qubit_per_cycle_lo", "p_qubit_per_cycle_hi",
                "p_obs_mean_per_cycle", "wall_sec", "shots_per_sec",
            ]:
                r[k] = float(r[k])
            rows.append(r)
    return rows


def find_crossing(curve_a, curve_b, key="p_qubit_per_cycle"):
    """Find log-log linear interpolation crossing p* where curve_a(p*) == curve_b(p*)."""
    by_p_a = {r["p_phys"]: r[key] for r in curve_a if r[key] > 0}
    by_p_b = {r["p_phys"]: r[key] for r in curve_b if r[key] > 0}
    ps = sorted(set(by_p_a) & set(by_p_b))
    crossings = []
    for i in range(len(ps) - 1):
        p1, p2 = ps[i], ps[i + 1]
        d1 = math.log(by_p_a[p1]) - math.log(by_p_b[p1])
        d2 = math.log(by_p_a[p2]) - math.log(by_p_b[p2])
        if d1 == 0:
            crossings.append(p1)
        elif d1 * d2 < 0:
            t = d1 / (d1 - d2)
            log_p = math.log(p1) + t * (math.log(p2) - math.log(p1))
            crossings.append(math.exp(log_p))
    return crossings


def find_pseudo_threshold(curve, key="p_qubit_per_cycle"):
    """Find p* where curve[key](p*) == p* (log-log interpolation)."""
    pts = sorted([(r["p_phys"], r[key]) for r in curve if r[key] > 0])
    for i in range(len(pts) - 1):
        p1, y1 = pts[i]
        p2, y2 = pts[i + 1]
        d1 = math.log(y1) - math.log(p1)
        d2 = math.log(y2) - math.log(p2)
        if d1 * d2 <= 0 and (d1 != d2):
            t = d1 / (d1 - d2)
            return math.exp(math.log(p1) + t * (math.log(p2) - math.log(p1)))
    return None


def fit_power_law(curve, p_max=0.005, key="p_qubit_per_cycle"):
    """Fit log(p_L) = a + alpha * log(p) over sub-threshold points with >= 3 observed errors."""
    pts = [(r["p_phys"], r[key]) for r in curve if r["p_phys"] <= p_max and r["block_errors"] >= 3 and r[key] > 0]
    if len(pts) < 2:
        pts = [(r["p_phys"], r[key]) for r in curve if r["p_phys"] <= p_max and r["block_errors"] >= 1 and r[key] > 0]
    if len(pts) < 2:
        return None
    xs = np.array([math.log(p) for p, _ in pts])
    ys = np.array([math.log(y) for _, y in pts])
    alpha, intercept = np.polyfit(xs, ys, 1)
    return {"alpha": float(alpha), "C": float(math.exp(intercept)), "n_pts": len(pts)}


def sc_log_linear_model(sc_rows, p_phys):
    """
    At fixed physical error rate p_phys, fit log(p_q_cyc) = a + b * d over measured rotated
    surface codes with >= 3 observed errors, returning exact Lambda = exp(-2*b) and helper
    to solve for equivalent surface-code distance d_eq matching any target logical error rate.
    """
    pts = sorted(
        [(r["d_code"], r["p_qubit_per_cycle"], r["block_errors"], r["shots"]) for r in sc_rows if abs(r["p_phys"] - p_phys) < 1e-9],
        key=lambda x: x[0],
    )
    fit_pts = [(d, y) for d, y, err, _ in pts if err >= 3 and y > 0]
    if len(fit_pts) < 2:
        fit_pts = [(d, y) for d, y, err, _ in pts if err >= 1 and y > 0]
    if len(fit_pts) < 2:
        return None
    ds = np.array([d for d, _ in fit_pts], dtype=float)
    ys = np.array([math.log(y) for _, y in fit_pts], dtype=float)
    slope, intercept = np.polyfit(ds, ys, 1)
    lam = math.exp(-2.0 * slope)  # error suppression factor per +2 distance
    return {
        "p_phys": p_phys,
        "slope": float(slope),
        "intercept": float(intercept),
        "lambda_d2": float(lam),
        "fit_distances": [int(d) for d, _ in fit_pts],
        "measured": {int(d): {"p_q_cyc": y, "err": err, "shots": sh} for d, y, err, sh in pts},
    }


def solve_equiv_sc_distance(sc_model, target_p_q_cyc: float):
    """
    Given a target per-logical-qubit per-cycle error rate, return:
      - d_interp: exact continuous equivalent rotated surface code distance from log-linear fit
      - d_meas_match: smallest measured rotated surface code distance with p_q_cyc <= target (if in range)
      - d_ceil_odd: smallest odd integer >= d_interp (standard odd-distance rotated surface code)
    """
    if sc_model is None or target_p_q_cyc <= 0:
        return None
    # First check direct bracketed piecewise interpolation among measured points
    meas = sorted([(d, v["p_q_cyc"]) for d, v in sc_model["measured"].items() if v["err"] >= 1 and v["p_q_cyc"] > 0])
    d_piece = None
    in_measured_range = False
    for i in range(len(meas) - 1):
        d1, y1 = meas[i]
        d2, y2 = meas[i + 1]
        if y1 >= target_p_q_cyc >= y2 and y1 > y2:
            t = (math.log(y1) - math.log(target_p_q_cyc)) / (math.log(y1) - math.log(y2))
            d_piece = d1 + t * (d2 - d1)
            in_measured_range = True
            break
    # Also compute log-linear fit estimate
    d_fit = (math.log(target_p_q_cyc) - sc_model["intercept"]) / sc_model["slope"]
    d_est = d_piece if d_piece is not None else d_fit
    d_ceil_int = max(3, int(math.ceil(d_est)))
    d_ceil_odd = d_ceil_int if (d_ceil_int % 2 == 1) else d_ceil_int + 1
    return {
        "d_equiv_cont": round(float(d_est), 2),
        "d_equiv_fit": round(float(d_fit), 2),
        "in_measured_sc_range": in_measured_range,
        "d_ceil_int": d_ceil_int,
        "d_ceil_odd": d_ceil_odd,
    }


def main():
    res_dir = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path("experiments/qldpc_2d_threshold_bench/results")
    bb_rows = load_csv(res_dir / "bb_bposd_bench.csv")
    sc_rows = load_csv(res_dir / "surface_code_bench.csv")
    xm_rows = load_csv(res_dir / "bb_xmem_check.csv")
    bonus_rows = load_csv(res_dir / "bb_bonus_bench.csv")

    by_code = {}
    for r in bb_rows + bonus_rows:
        by_code.setdefault(r["code_id"], []).append(r)

    sc_by_d = {}
    for r in sc_rows:
        sc_by_d.setdefault(r["d_code"], []).append(r)

    summary = {
        "bb_codes": {},
        "bb_threshold_crossings": {},
        "surface_code_threshold_crossings": {},
        "surface_code_models": {},
        "physical_qubit_savings_equal_pL": {},
        "xmem_symmetry": [],
    }

    print("=== 1. BB CODE SUMMARY (POWER-LAW SLOPES & PSEUDO-THRESHOLDS) ===")
    for cid, rows in sorted(by_code.items()):
        rows = sorted(rows, key=lambda r: r["p_phys"])
        r0 = rows[0]
        pt_q = find_pseudo_threshold(rows, "p_qubit_per_cycle")
        pt_b = find_pseudo_threshold(rows, "p_block_per_cycle")
        fit = fit_power_law(rows, p_max=0.005, key="p_qubit_per_cycle")
        tot_shots = sum(r["shots"] for r in rows)
        summary["bb_codes"][cid] = {
            "n_data": r0["n_data"],
            "n_total": r0["n_total"],
            "k": r0["k"],
            "d_code": r0["d_code"],
            "rounds": r0["rounds"],
            "total_shots": tot_shots,
            "pseudo_threshold_qubit_per_cycle": pt_q,
            "pseudo_threshold_block_per_cycle": pt_b,
            "power_law_fit": fit,
            "data_qubits_per_logical": round(r0["n_data"] / r0["k"], 2),
            "total_qubits_per_logical": round(r0["n_total"] / r0["k"], 2),
        }
        print(
            f"{cid:18s} [[{r0['n_data']},{r0['k']},{r0['d_code']}]] total_q/k={r0['n_total']/r0['k']:5.1f} "
            f"shots={tot_shots:7d} p_pseudo(q/cyc)={pt_q if pt_q else 0:.5f} "
            f"p_pseudo(blk/cyc)={pt_b if pt_b else 0:.5f} slope_alpha={fit['alpha'] if fit else 0:.2f}"
        )

    print("\n=== 2. THRESHOLD CROSSINGS p_th ===")
    bb_pairs = [
        ("bb6x6_72_12_6", "bb12x6_144_12_12"),
        ("bb6x6_72_12_6", "bb15x6_180_8_16"),
        ("bb6x6_72_12_6", "bb18x6_216_12_12"),
        ("bb6x6_72_12_6", "bb12x9_216_8_14"),
        ("bb12x6_144_12_12", "bb15x6_180_8_16"),
        ("bb18x6_216_12_12", "bb15x6_180_8_16"),
        ("bb12x9_216_8_14", "bb15x6_180_8_16"),
    ]
    for a, b in bb_pairs:
        if a in by_code and b in by_code:
            cq = find_crossing(by_code[a], by_code[b], "p_qubit_per_cycle")
            cb = find_crossing(by_code[a], by_code[b], "p_block_per_cycle")
            summary["bb_threshold_crossings"][f"{a}_vs_{b}"] = {"p_qubit_per_cycle": cq, "p_block_per_cycle": cb}
            print(f"BB crossing {a:18s} vs {b:18s}: q/cyc={[round(x,5) for x in cq]}  blk/cyc={[round(x,5) for x in cb]}")

    for d1, d2 in [(5, 7), (7, 9), (9, 11), (11, 13), (13, 15), (15, 17)]:
        if d1 in sc_by_d and d2 in sc_by_d:
            cq = find_crossing(sc_by_d[d1], sc_by_d[d2], "p_qubit_per_cycle")
            summary["surface_code_threshold_crossings"][f"d{d1}_vs_d{d2}"] = cq
            print(f"SC crossing d={d1:2d} vs d={d2:2d}: {[round(x,5) for x in cq]}")

    print("\n=== 3. ROTATED SURFACE CODE SUPPRESSION FACTOR LAMBDA & EQUAL-pL QUBIT SAVINGS ===")
    for p_eval in [0.001, 0.002, 0.003, 0.004]:
        sc_m = sc_log_linear_model(sc_rows, p_eval)
        if sc_m is None:
            continue
        summary["surface_code_models"][f"{p_eval:.4f}"] = sc_m
        print(f"\n--- At p_phys = {p_eval:.4f} (Rotated Surface Code Lambda_d2 = {sc_m['lambda_d2']:.2f}x per +2 distance) ---")
        rows_at_p = {}
        for cid, rows in sorted(by_code.items()):
            match = [r for r in rows if abs(r["p_phys"] - p_eval) < 1e-9]
            if not match:
                continue
            r = match[0]
            # Use measured p_q_cyc if errors >= 1, else report upper-bound (Wilson 95% HI) honestly!
            if r["block_errors"] >= 1:
                use_p = r["p_qubit_per_cycle"]
                kind = "MEASURED"
            else:
                use_p = r["p_qubit_per_cycle_hi"]
                kind = "UPPER_BOUND_95CI"
            eq = solve_equiv_sc_distance(sc_m, use_p)
            if eq is None:
                continue
            d_c = eq["d_equiv_cont"]
            d_odd = eq["d_ceil_odd"]
            # Continuous and odd-integer surface code physical qubit counts for k logical qubits
            sc_tot_cont = r["k"] * (2 * d_c * d_c - 1)
            sc_data_cont = r["k"] * (d_c * d_c)
            sc_tot_odd = r["k"] * (2 * d_odd * d_odd - 1)
            sc_data_odd = r["k"] * (d_odd * d_odd)
            sav_tot_cont = sc_tot_cont / r["n_total"]
            sav_data_cont = sc_data_cont / r["n_data"]
            sav_tot_odd = sc_tot_odd / r["n_total"]
            sav_data_odd = sc_data_odd / r["n_data"]
            rec = {
                "status": kind,
                "shots": r["shots"],
                "block_errors": r["block_errors"],
                "p_q_cyc": r["p_qubit_per_cycle"],
                "p_q_cyc_ci95_lo": r["p_qubit_per_cycle_lo"],
                "p_q_cyc_ci95_hi": r["p_qubit_per_cycle_hi"],
                "equiv_sc": eq,
                "savings_total_phys_cont": round(sav_tot_cont, 2),
                "savings_data_only_cont": round(sav_data_cont, 2),
                "savings_total_phys_odd_sc": round(sav_tot_odd, 2),
                "savings_data_only_odd_sc": round(sav_data_odd, 2),
                "sc_total_qubits_for_k_odd": sc_tot_odd,
                "bb_total_qubits": r["n_total"],
            }
            rows_at_p[cid] = rec
            pfx = ">=" if kind != "MEASURED" else "  "
            print(
                f"  {cid:18s} ({kind:15s}) err={r['block_errors']:4d}/{r['shots']:6d} "
                f"p_q/cyc={r['p_qubit_per_cycle']:.3e} (95%hi={r['p_qubit_per_cycle_hi']:.3e}) -> "
                f"SC d_eq={pfx}{d_c:5.2f} (d_odd={pfx}{d_odd:2d}, in_range={eq['in_measured_sc_range']}) | "
                f"Qubit Savings (total phys): {pfx}{sav_tot_cont:5.2f}x (odd SC: {pfx}{sav_tot_odd:5.2f}x, {sc_tot_odd} vs {r['n_total']} q)"
            )
        summary["physical_qubit_savings_equal_pL"][f"{p_eval:.4f}"] = rows_at_p

    if xm_rows:
        print("\n=== 4. X-MEMORY VS Z-MEMORY SYMMETRY CHECK ===")
        for xr in xm_rows:
            cid = xr["code_id"]
            p = xr["p_phys"]
            z_match = [r for r in by_code.get(cid, []) if abs(r["p_phys"] - p) < 1e-9]
            if z_match:
                zr = z_match[0]
                ratio = xr["p_qubit_per_cycle"] / zr["p_qubit_per_cycle"] if zr["p_qubit_per_cycle"] > 0 else None
                summary["xmem_symmetry"].append({
                    "code_id": cid, "p_phys": p,
                    "x_p_q_cyc": xr["p_qubit_per_cycle"], "x_err": xr["block_errors"], "x_shots": xr["shots"],
                    "z_p_q_cyc": zr["p_qubit_per_cycle"], "z_err": zr["block_errors"], "z_shots": zr["shots"],
                    "x_over_z_ratio": round(ratio, 3) if ratio is not None else None,
                })
                print(
                    f"  {cid:18s} p={p:.4f} X-mem={xr['p_qubit_per_cycle']:.3e} ({xr['block_errors']}/{xr['shots']}) "
                    f"vs Z-mem={zr['p_qubit_per_cycle']:.3e} ({zr['block_errors']}/{zr['shots']}) ratio={ratio if ratio else 0:.2f}"
                )

    out_json = res_dir / "summary_metrics.json"
    out_json.write_text(json.dumps(summary, indent=2))
    print(f"\nWrote {out_json}")


if __name__ == "__main__":
    main()
