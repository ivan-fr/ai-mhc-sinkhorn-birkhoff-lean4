#!/usr/bin/env python3
"""Adversarial negative tamper / falsifiability test suite (18 mutations across Python & C99)."""

import copy
import json
import pathlib
import subprocess
import sys
import tempfile


ROOT = pathlib.Path(__file__).resolve().parents[2]
CERT_PATH = ROOT / "data" / "mhc_certificates.json"
PY_VERIFIER = ROOT / "verifiers" / "python" / "verify_mhc_certs.py"
C99_SRC = ROOT / "verifiers" / "c99" / "verify_mhc_certs.c"


def build_mutations(base: dict):
    muts = []

    def add(name, fn):
        d = copy.deepcopy(base)
        fn(d)
        muts.append((name, d))

    add("01_unknown_top_key", lambda d: d.__setitem__("injected_key", 1))
    add("02_missing_section", lambda d: d.pop("bvn24_s4_permutations"))
    add("03_spec_order_swapped", lambda d: d["reference_spec"].__setitem__("iteration_order", "T_c(T_r(M))"))
    add("04_bb_tighten_false_ub", lambda d: d["birkhoff_bushell_exact"][2].__setitem__("certified_col_sum_ub", [10000, 10000]))
    add("05_star_false_single_layer", lambda d: d["star_exact_lower_bound"].__setitem__("single_layer_col0_exact", [29, 27]))
    add("06_star_false_60layer_lb", lambda d: d["star_exact_lower_bound"].__setitem__("composite_60layer_col0_lb", [2600, 1000]))
    add("07_pos_zero_entry", lambda d: d["positive_dyadic_witnesses"]["cases"][0]["init_num"][0].__setitem__(1, 0))
    add("08_pos_tamper_b20_lo", lambda d: d["positive_dyadic_witnesses"]["cases"][1]["b20_lo"][0].__setitem__(0, d["positive_dyadic_witnesses"]["cases"][1]["b20_lo"][0][0] + 1))
    add("09_pos_inflate_60layer_lb", lambda d: d["positive_dyadic_witnesses"]["cases"][2].__setitem__("col0_60layer_lb", [39000, 10000]))
    add("10_bf16_wrong_sum_hex", lambda d: d["hardware_precision"]["bf16_benign_row_drift"].__setitem__("sum_hex", "0x408f"))
    add("11_bf16_inflate_60layer_lb", lambda d: d["hardware_precision"]["bf16_benign_row_drift"].__setitem__("composite_60layer_lb", [16000, 10000]))
    add("12_fp8_wrong_taylor_lb", lambda d: d["hardware_precision"]["fp8_e4m3fn_delta7_underflow"].__setitem__("taylor_e7_strict_lb", 2000))
    add("13_s4_duplicate_perm", lambda d: d["bvn24_s4_permutations"].__setitem__(23, d["bvn24_s4_permutations"][0]))
    add("14_dual_newton_tamper_det", lambda d: d["dual_newton_3x3_cramer"]["det_exact"].__setitem__(0, d["dual_newton_3x3_cramer"]["det_exact"][0] + 1))
    add("15_bf16_ftz_false_delta87", lambda d: d["hardware_precision"]["bf16_exact_underflow_thresholds"].__setitem__("ftz_delta_underflow", 87))
    add("16_bf16_ieee_false_delta89", lambda d: d["hardware_precision"]["bf16_exact_underflow_thresholds"].__setitem__("ieee_delta_underflow", 89))
    add("17_bf16_b2_wrong_row3_sum", lambda d: d["hardware_precision"]["bf16_sequential_full_matrix_b2"]["row_sums_hex"].__setitem__(3, "0x408f"))
    add("18_bf16_b2_false_contraction", lambda d: d["hardware_precision"]["bf16_sequential_full_matrix_b2"].__setitem__("fwd_60layer_bracket", [943000, 943100, 1000000]))

    return muts


def main() -> None:
    base = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    muts = build_mutations(base)
    with tempfile.TemporaryDirectory() as td:
        c99_bin = pathlib.Path(td) / "verify_mhc_certs"
        subprocess.run(
            [
                "cc", "-std=c99", "-Wall", "-Wextra", "-Wpedantic",
                "-pedantic-errors", "-Werror", "-O2",
                "-o", str(c99_bin), str(C99_SRC),
            ],
            check=True,
        )
        for name, mutated in muts:
            p = pathlib.Path(td) / f"{name}.json"
            p.write_text(json.dumps(mutated), encoding="utf-8")
            r_py = subprocess.run([sys.executable, str(PY_VERIFIER), str(p)], capture_output=True, text=True)
            if r_py.returncode == 0:
                raise AssertionError(f"Python verifier FAILED to reject tampered case {name}")
            r_c = subprocess.run([str(c99_bin), str(p)], capture_output=True, text=True)
            if r_c.returncode == 0:
                raise AssertionError(f"C99 verifier FAILED to reject tampered case {name}")
    print(f"NEGATIVE TAMPER SUITE PASS: {len(muts)}/{len(muts)} mutations rejected by Python and {len(muts)}/{len(muts)} by strict ISO C99")


if __name__ == "__main__":
    main()
