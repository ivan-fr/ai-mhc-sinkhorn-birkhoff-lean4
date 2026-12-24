#!/usr/bin/env python3
"""Independent zero-float exact rational verifier for DeepSeek mHC Birkhoff-Sinkhorn certificates.

Verifies every mathematical claim in data/mhc_certificates.json strictly in Python
arbitrary-precision integers and fractions.Fraction (ZERO floating-point operations).
Supports --ast-zero-float self-inspection to prove absence of float literals/calls.
"""

import ast
import json
import pathlib
import sys
from fractions import Fraction


EXPECTED_TOP_KEYS = {
    "schema_version",
    "paper",
    "reference_spec",
    "birkhoff_bushell_exact",
    "star_exact_lower_bound",
    "positive_dyadic_witnesses",
    "hardware_precision",
    "bvn24_s4_permutations",
    "dual_newton_3x3_cramer",
}


def check_ast_zero_float(script_path: pathlib.Path) -> None:
    tree = ast.parse(script_path.read_text(encoding="utf-8"), filename=str(script_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"AST zero-float violation: float literal {node.value!r}")
        if isinstance(node, ast.Name) and node.id == "float":
            if isinstance(node.ctx, ast.Load):
                # Allow only inside this AST checker's isinstance(node.value, float) check
                continue
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("AST zero-float violation: float() call detected")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"AST zero-float violation: bare '/' division at line {node.lineno}")


def qdiv(a: Fraction, b: Fraction) -> Fraction:
    if b.numerator == 0:
        raise ZeroDivisionError("Exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def parse_frac(pair) -> Fraction:
    if not (isinstance(pair, list) and len(pair) == 2 and all(isinstance(v, int) and not isinstance(v, bool) for v in pair)):
        raise AssertionError(f"Invalid rational pair: {pair!r}")
    if pair[1] <= 0:
        raise AssertionError(f"Non-positive denominator in {pair!r}")
    return Fraction(pair[0], pair[1])


def reject_floats_in_json(obj, path="root") -> None:
    if isinstance(obj, float):
        raise AssertionError(f"Float detected in certificate JSON at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            reject_floats_in_json(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            reject_floats_in_json(v, f"{path}[{idx}]")


def decode_bf16_pos(code_hex: str) -> Fraction:
    code = int(code_hex, 16)
    if code < 0 or code >= 0x7F80:
        raise AssertionError(f"Invalid positive finite BF16 code: {code_hex}")
    e = (code >> 7) & 0xFF
    m = code & 0x7F
    if e == 0:
        return Fraction(m, 1 << 133)
    if e >= 134:
        return Fraction((128 + m) * (1 << (e - 134)), 1)
    return Fraction(128 + m, 1 << (134 - e))


def verify_bf16_pos_rne(x: Fraction, code_hex: str) -> None:
    code = int(code_hex, 16)
    v = decode_bf16_pos(code_hex)
    vlo = decode_bf16_pos(hex(code - 1))
    vhi = decode_bf16_pos(hex(code + 1))
    if code % 2 == 0:
        if not (vlo + v <= 2 * x <= v + vhi):
            raise AssertionError(f"BF16 even-code RNE failed for {x} -> {code_hex}")
    else:
        if not (vlo + v < 2 * x < v + vhi):
            raise AssertionError(f"BF16 odd-code RNE failed for {x} -> {code_hex}")


def decode_fp8_e4m3fn_pos(code_hex: str) -> Fraction:
    code = int(code_hex, 16)
    if code < 0 or code >= 127:
        raise AssertionError(f"Invalid positive finite FP8 E4M3FN code: {code_hex}")
    e = (code >> 3) & 0xF
    m = code & 0x7
    if e == 0:
        return Fraction(m, 512)
    if e >= 10:
        return Fraction((8 + m) * (1 << (e - 10)), 1)
    return Fraction(8 + m, 1 << (10 - e))


def transpose4(M):
    return [[M[i][j] for i in range(4)] for j in range(4)]


def iv_row_norm4(lo, hi, D):
    nlo = [[0] * 4 for _ in range(4)]
    nhi = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            other_hi = sum(hi[i][k] for k in range(4) if k != j)
            other_lo = sum(lo[i][k] for k in range(4) if k != j)
            dhi = lo[i][j] + other_hi
            dlo = hi[i][j] + other_lo
            if dhi <= 0 or dlo <= 0:
                raise AssertionError("Non-positive monotone denominator")
            nlo[i][j] = (lo[i][j] * D) // dhi
            nhi[i][j] = (hi[i][j] * D + dlo - 1) // dlo
    return nlo, nhi


def iv_col_norm4(lo, hi, D):
    tlo, thi = iv_row_norm4(transpose4(lo), transpose4(hi), D)
    return transpose4(tlo), transpose4(thi)


def iv_matmul4(alo, ahi, blo, bhi, D):
    clo = [[0] * 4 for _ in range(4)]
    chi = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            slo = sum(alo[i][k] * blo[k][j] for k in range(4))
            shi = sum(ahi[i][k] * bhi[k][j] for k in range(4))
            clo[i][j] = slo // D
            chi[i][j] = (shi + D - 1) // D
    return clo, chi


def iv_matpow60(b20_lo, b20_hi, D):
    p2 = iv_matmul4(b20_lo, b20_hi, b20_lo, b20_hi, D)
    p4 = iv_matmul4(p2[0], p2[1], p2[0], p2[1], D)
    p8 = iv_matmul4(p4[0], p4[1], p4[0], p4[1], D)
    p16 = iv_matmul4(p8[0], p8[1], p8[0], p8[1], D)
    p32 = iv_matmul4(p16[0], p16[1], p16[0], p16[1], D)
    p48 = iv_matmul4(p32[0], p32[1], p16[0], p16[1], D)
    p12 = iv_matmul4(p8[0], p8[1], p4[0], p4[1], D)
    return iv_matmul4(p48[0], p48[1], p12[0], p12[1], D)


def verify_certificates(cert_path: pathlib.Path) -> None:
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise AssertionError("Top-level JSON must be an object")
    reject_floats_in_json(data)

    keys = set(data.keys())
    if keys != EXPECTED_TOP_KEYS:
        raise AssertionError(f"Top-level key mismatch: extra={keys - EXPECTED_TOP_KEYS}, missing={EXPECTED_TOP_KEYS - keys}")

    spec = data["reference_spec"]
    if spec["expansion_rate_n"] != 4 or spec["sinkhorn_t_max"] != 20 or spec["depth_L"] != 60 or spec["iteration_order"] != "T_r(T_c(M))":
        raise AssertionError(f"Unexpected reference_spec: {spec}")

    # 1. Exact Birkhoff-Bushell contraction ceilings
    bb = data["birkhoff_bushell_exact"]
    if len(bb) != 3:
        raise AssertionError(f"Expected 3 Birkhoff-Bushell cases, got {len(bb)}")
    for case in bb:
        n = case["n"]
        kappa = case["kappa"]
        t = case["t"]
        m = case["exponent_2t_minus_1"]
        if n != 4 or kappa < 2 or t < 1 or m != 2 * t - 1:
            raise AssertionError(f"Invalid Birkhoff-Bushell params: {case}")
        ub = parse_frac(case["certified_col_sum_ub"])
        p = (kappa - 1) ** m
        q = (kappa + 1) ** m
        a = q + p
        b = q - p
        col_ub = Fraction(n * a * a, a * a + (n - 1) * b * b)
        if not (col_ub <= ub):
            raise AssertionError(f"Birkhoff-Bushell bound failed for kappa={kappa}, t={t}: {col_ub} > {ub}")

    # 2. Exact closed-form O(1/t) Star lower bound
    st = data["star_exact_lower_bound"]
    if st["n"] != 4 or st["t_max"] != 20 or st["L"] != 60:
        raise AssertionError("Star lower bound parameter mismatch")
    single_exact = parse_frac(st["single_layer_col0_exact"])
    comp_lb = parse_frac(st["composite_60layer_col0_lb"])
    decay = parse_frac(st["decay_ratio_exact"])
    # Independently simulate exact rational Sinkhorn-20 on U_4
    M = [[Fraction(1) if (j == 0 or i == j) else Fraction(0) for j in range(4)] for i in range(4)]
    for _ in range(20):
        for j in range(4):
            cs = sum(M[i][j] for i in range(4))
            for i in range(4):
                M[i][j] = qdiv(M[i][j], cs)
        for i in range(4):
            rs = sum(M[i][j] for j in range(4))
            for j in range(4):
                M[i][j] = qdiv(M[i][j], rs)
    c0_exact = sum(M[i][0] for i in range(4))
    if c0_exact != single_exact or M[1][1] != decay:
        raise AssertionError(f"Star exact Sinkhorn-20 mismatch: col0={c0_exact}, diag={M[1][1]}")
    comp_exact = Fraction(1) + Fraction(3) * (Fraction(1) - decay ** 60)
    if not (comp_lb < comp_exact):
        raise AssertionError(f"Star 60-layer composite bound failed: {comp_lb} >= {comp_exact}")

    # 3. Strictly positive 2^64-dyadic monotone interval witnesses
    pos_sec = data["positive_dyadic_witnesses"]
    if pos_sec["dyadic_scale_exp2"] != 64:
        raise AssertionError("Expected dyadic_scale_exp2 == 64")
    D = 1 << 64
    cases = pos_sec["cases"]
    if len(cases) != 3:
        raise AssertionError(f"Expected 3 strictly positive witnesses, got {len(cases)}")
    for c in cases:
        init = c["init_num"]
        if len(init) != 4 or any(len(r) != 4 for r in init):
            raise AssertionError(f"Invalid 4x4 init matrix in {c['name']}")
        for i in range(4):
            for j in range(4):
                if init[i][j] <= 0:
                    raise AssertionError(f"Non-positive entry in strictly positive witness {c['name']}")
        lo = [row[:] for row in init]
        hi = [row[:] for row in init]
        for _ in range(20):
            lo, hi = iv_col_norm4(lo, hi, D)
            lo, hi = iv_row_norm4(lo, hi, D)
        if lo != c["b20_lo"] or hi != c["b20_hi"]:
            raise AssertionError(f"b20 enclosure mismatch for {c['name']}")
        p60_lo, p60_hi = iv_matpow60(lo, hi, D)
        if p60_lo != c["p60_lo"] or p60_hi != c["p60_hi"]:
            raise AssertionError(f"p60 enclosure mismatch for {c['name']}")
        lb1 = parse_frac(c["col0_1layer_lb"])
        lb60 = parse_frac(c["col0_60layer_lb"])
        c0_20 = sum(lo[i][0] for i in range(4))
        c0_60 = sum(p60_lo[i][0] for i in range(4))
        if not (lb1.numerator * D < c0_20 * lb1.denominator):
            raise AssertionError(f"1-layer col0 lower bound failed for {c['name']}")
        if not (lb60.numerator * D < c0_60 * lb60.denominator):
            raise AssertionError(f"60-layer col0 lower bound failed for {c['name']}")

    # 4. Hardware precision counterexamples
    hw = data["hardware_precision"]
    bf = hw["bf16_benign_row_drift"]
    in_vals = [decode_bf16_pos(h) for h in bf["in_hex"]]
    if len(in_vals) != 4 or in_vals != [parse_frac(p) for p in bf["in_exact"]]:
        raise AssertionError("BF16 input decode mismatch")
    sum_val = decode_bf16_pos(bf["sum_hex"])
    if sum_val != parse_frac(bf["sum_exact"]):
        raise AssertionError("BF16 sum decode mismatch")
    verify_bf16_pos_rne(sum(in_vals), bf["sum_hex"])
    out_vals = [decode_bf16_pos(h) for h in bf["out_hex"]]
    if len(out_vals) != 4 or out_vals != [parse_frac(p) for p in bf["out_exact"]]:
        raise AssertionError("BF16 output decode mismatch")
    for xv, oh in zip(in_vals, bf["out_hex"]):
        verify_bf16_pos_rne(qdiv(xv, sum_val), oh)
    norm_sum = sum(out_vals)
    if norm_sum != parse_frac(bf["normalized_row_sum_exact"]) or norm_sum <= Fraction(1):
        raise AssertionError("BF16 normalized row sum mismatch")
    bf_lb60 = parse_frac(bf["composite_60layer_lb"])
    if not (bf_lb60 < norm_sum ** 60):
        raise AssertionError("BF16 60-layer amplification bound failed")

    fp8 = hw["fp8_e4m3fn_delta7_underflow"]
    min_pos = decode_fp8_e4m3fn_pos(fp8["min_pos_hex"])
    if min_pos != parse_frac(fp8["min_pos_exact"]) or parse_frac(fp8["flush_threshold_exact"]) * 2 != min_pos:
        raise AssertionError("FP8 E4M3FN min_pos / flush threshold mismatch")
    t_sum = Fraction(0)
    term = Fraction(1)
    for k in range(fp8["taylor_order"] + 1):
        if k > 0:
            term = qdiv(term * fp8["delta"], Fraction(k))
        t_sum += term
    if t_sum != parse_frac(fp8["taylor_e7_exact"]) or not (t_sum > fp8["taylor_e7_strict_lb"]):
        raise AssertionError("FP8 Taylor e^7 verification failed")
    e7_lo = sum(Fraction(1, fact) for fact in [1, 1, 2, 6, 24, 120, 720, 5040])
    e7_hi = e7_lo + Fraction(1, 7 * 5040)
    fp8_e_ub = parse_frac(fp8["e_rational_ub"])
    if fp8_e_ub < e7_hi or not (fp8_e_ub ** fp8["delta_survives"] < fp8["taylor_e7_strict_lb"]):
        raise AssertionError("FP8 delta=6 minimality verification failed")

    # 4b. Contrast Model B: sequential left-to-right BF16 accumulation (1023/1024 -> < 0.9431)
    bseq = hw["bf16_sequential_row_contraction"]
    seq_in = [decode_bf16_pos(h) for h in bseq["in_hex"]]
    ps = bseq["partial_sums_hex"]
    if len(seq_in) != 4 or len(ps) != 3:
        raise AssertionError("BF16 sequential schema mismatch")
    verify_bf16_pos_rne(seq_in[0] + seq_in[1], ps[0])
    verify_bf16_pos_rne(decode_bf16_pos(ps[0]) + seq_in[2], ps[1])
    verify_bf16_pos_rne(decode_bf16_pos(ps[1]) + seq_in[3], ps[2])
    seq_sum_val = decode_bf16_pos(ps[2])
    if seq_sum_val != parse_frac(bseq["sum_exact"]):
        raise AssertionError("BF16 sequential sum decode mismatch")
    seq_out = [decode_bf16_pos(h) for h in bseq["out_hex"]]
    for xv, oh in zip(seq_in, bseq["out_hex"]):
        verify_bf16_pos_rne(qdiv(xv, seq_sum_val), oh)
    seq_norm_sum = sum(seq_out)
    if seq_norm_sum != parse_frac(bseq["normalized_row_sum_exact"]):
        raise AssertionError("BF16 sequential normalized row sum mismatch")
    if not (seq_norm_sum ** 60 < parse_frac(bseq["composite_60layer_ub"])):
        raise AssertionError("BF16 sequential 60-layer contraction bound failed")

    # 4b2. Model B2: full 4x4 fixed column-order sequential BF16 matrix (non-associative symmetry breaking)
    b2 = hw["bf16_sequential_full_matrix_b2"]
    va, vb = decode_bf16_pos("0x3f81"), decode_bf16_pos("0x3f93")
    r2p = b2["row2_partial_sums_hex"]
    r3p = b2["row3_partial_sums_hex"]
    verify_bf16_pos_rne(vb + vb, r2p[0])
    verify_bf16_pos_rne(decode_bf16_pos(r2p[0]) + va, r2p[1])
    verify_bf16_pos_rne(decode_bf16_pos(r2p[1]) + vb, r2p[2])
    verify_bf16_pos_rne(vb + vb, r3p[0])
    verify_bf16_pos_rne(decode_bf16_pos(r3p[0]) + vb, r3p[1])
    verify_bf16_pos_rne(decode_bf16_pos(r3p[1]) + va, r3p[2])
    if b2["row_sums_hex"] != [ps[2], ps[2], r2p[2], r3p[2]]:
        raise AssertionError("Model B2 row_sums_hex mismatch")
    M_num = b2["matrix_num_over_1024"]
    if len(M_num) != 4 or any(len(r) != 4 for r in M_num):
        raise AssertionError("Model B2 matrix shape invalid")
    # Independently verify each entry of M_num matches BF16 RNE quotient of circulant entry / row_sum
    for i in range(4):
        rs_val = decode_bf16_pos(b2["row_sums_hex"][i])
        for j in range(4):
            num_ij = va if i == j else vb
            q_ij = qdiv(num_ij, rs_val)
            # Check exact match with BF16 code whose value is M_num[i][j] / 1024
            expected_frac = Fraction(M_num[i][j], 1024)
            # Map M_num[i][j] back to exact BF16 code (231->0x3e67, 233->0x3e69, 264->0x3e84, 266->0x3e85)
            code_map = {231: "0x3e67", 233: "0x3e69", 264: "0x3e84", 266: "0x3e85"}
            if M_num[i][j] not in code_map or decode_bf16_pos(code_map[M_num[i][j]]) != expected_frac:
                raise AssertionError(f"Model B2 unexpected entry {M_num[i][j]}")
            verify_bf16_pos_rne(q_ij, code_map[M_num[i][j]])
    # Exact 60th matrix power of integer matrix M_num (over 1024^60)
    def int_matmul4(A, B):
        return [[sum(A[r][k] * B[k][c] for k in range(4)) for c in range(4)] for r in range(4)]
    P_int = [[1 if r == c else 0 for c in range(4)] for r in range(4)]
    base_int = M_num
    exp_rem = 60
    while exp_rem > 0:
        if exp_rem & 1:
            P_int = int_matmul4(P_int, base_int)
        exp_rem >>= 1
        if exp_rem > 0:
            base_int = int_matmul4(base_int, base_int)
    d60 = 1024 ** 60
    fwd_max = max(sum(P_int[r]) for r in range(4))
    bwd_max = max(sum(P_int[r][c] for r in range(4)) for c in range(4))
    fl, fh, fd = b2["fwd_60layer_bracket"]
    bl, bh, bd = b2["bwd_60layer_bracket"]
    if not (fl * d60 < fwd_max * fd < fh * d60):
        raise AssertionError("Model B2 60-layer forward bracket failed")
    if not (bl * d60 < bwd_max * bd < bh * d60):
        raise AssertionError("Model B2 60-layer backward bracket failed")

    # 4c. Exact minimal BF16 underflow thresholds (FTZ Delta=88, IEEE gradual Delta=93)
    bfu = hw["bf16_exact_underflow_thresholds"]
    e_lb = parse_frac(bfu["e_rational_lb"])
    e_ub = parse_frac(bfu["e_rational_ub"])
    if e_lb > e7_lo or e_ub < e7_hi:
        raise AssertionError(f"Invalid rational e bracket: [{e_lb}, {e_ub}] vs [{e7_lo}, {e7_hi}]")
    if decode_bf16_pos(bfu["ftz_min_normal_hex"]) != Fraction(1, 1 << bfu["ftz_exp2"]):
        raise AssertionError("BF16 FTZ min normal mismatch")
    if decode_bf16_pos(bfu["ieee_min_subnormal_hex"]) != Fraction(1, 1 << (bfu["ieee_flush_exp2"] - 1)):
        raise AssertionError("BF16 IEEE min subnormal mismatch")
    if not (e_lb ** bfu["ftz_delta_underflow"] > (1 << bfu["ftz_exp2"])):
        raise AssertionError("BF16 FTZ delta=88 underflow sufficiency failed")
    if not (e_ub ** bfu["ftz_delta_survives"] < (1 << bfu["ftz_exp2"])):
        raise AssertionError("BF16 FTZ delta=87 minimality failed")
    if not (e_lb ** bfu["ieee_delta_underflow"] > (1 << bfu["ieee_flush_exp2"])):
        raise AssertionError("BF16 IEEE delta=93 underflow sufficiency failed")
    if not (e_ub ** bfu["ieee_delta_survives"] < (1 << bfu["ieee_flush_exp2"])):
        raise AssertionError("BF16 IEEE delta=92 minimality failed")

    trap = hw["permanent_underflow_trap"]
    T = [[Fraction(1) if (j == 0 or i == 3) else Fraction(0) for j in range(4)] for i in range(4)]
    for step in range(1, trap["verified_horizon_t"] + 1):
        for j in range(4):
            cs = sum(T[i][j] for i in range(4))
            for i in range(4):
                T[i][j] = qdiv(T[i][j], cs)
        for i in range(4):
            rs = sum(T[i][j] for j in range(4))
            for j in range(4):
                T[i][j] = qdiv(T[i][j], rs)
        if step == 1:
            if T[3] != [parse_frac(p) for p in trap["trap_t1_row3_exact"]]:
                raise AssertionError("Trap t=1 row 3 mismatch")
        if not (sum(T[i][0] for i in range(4)) > trap["col0_permanent_strict_lb"]):
            raise AssertionError(f"Trap col0 <= 3 at step {step}")

    # 5. BvN-24 S_4 permutation completeness & Birkhoff preservation
    perms = data["bvn24_s4_permutations"]
    if len(perms) != 24:
        raise AssertionError(f"Expected 24 permutations, got {len(perms)}")
    seen = set()
    for p in perms:
        if sorted(p) != [0, 1, 2, 3]:
            raise AssertionError(f"Invalid S_4 permutation: {p}")
        tp = tuple(p)
        if tp in seen:
            raise AssertionError(f"Duplicate S_4 permutation: {p}")
        seen.add(tp)
    # Test exact Birkhoff closure on non-uniform rational simplex weights
    ws = [Fraction(k + 1, 300) for k in range(24)]
    assert sum(ws) == Fraction(1)
    B = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    for wk, p in zip(ws, perms):
        for i in range(4):
            B[i][p[i]] += wk
    for i in range(4):
        if sum(B[i]) != Fraction(1) or sum(B[r][i] for r in range(4)) != Fraction(1):
            raise AssertionError("BvN-24 convex combination failed Birkhoff check")

    # 6. Dual-Newton 3x3 Cramer exact witness
    dn = data["dual_newton_3x3_cramer"]
    P_num = dn["col_stochastic_P_num"]
    P_den = dn["col_stochastic_P_den"]
    if P_den <= 0 or len(P_num) != 4 or any(len(r) != 4 for r in P_num):
        raise AssertionError("Invalid Dual-Newton matrix P")
    P_q = [[Fraction(P_num[i][j], P_den) for j in range(4)] for i in range(4)]
    for j in range(4):
        if sum(P_q[i][j] for i in range(4)) != Fraction(1):
            raise AssertionError(f"Column {j} of P is not column-stochastic")
    lam = parse_frac(dn["damping_lam"])
    if lam <= 0:
        raise AssertionError("Damping lam must be strictly positive")
    r = [sum(P_q[i]) for i in range(4)]
    g = [r[i] - Fraction(1) for i in range(3)]
    h00 = r[0] - sum(P_q[0][j] ** 2 for j in range(4)) + lam
    h11 = r[1] - sum(P_q[1][j] ** 2 for j in range(4)) + lam
    h22 = r[2] - sum(P_q[2][j] ** 2 for j in range(4)) + lam
    h01 = -sum(P_q[0][j] * P_q[1][j] for j in range(4))
    h02 = -sum(P_q[0][j] * P_q[2][j] for j in range(4))
    h12 = -sum(P_q[1][j] * P_q[2][j] for j in range(4))
    # Verify exact 24-square identity on test vector x = (2, -3, 5)
    x = [Fraction(2), Fraction(-3), Fraction(5), Fraction(0)]
    q_hess = (
        (h00 - lam) * x[0] * x[0] + (h11 - lam) * x[1] * x[1] + (h22 - lam) * x[2] * x[2]
        + 2 * (h01 * x[0] * x[1] + h02 * x[0] * x[2] + h12 * x[1] * x[2])
    )
    q_24 = Fraction(0)
    for j in range(4):
        for a in range(4):
            for b in range(a + 1, 4):
                q_24 += P_q[a][j] * P_q[b][j] * (x[a] - x[b]) ** 2
    if q_hess != q_24 or q_24 <= 0:
        raise AssertionError("Dual-Newton 24-square Hessian identity failed")
    c00 = h11 * h22 - h12 * h12
    c01 = h02 * h12 - h01 * h22
    c02 = h01 * h12 - h02 * h11
    c11 = h00 * h22 - h02 * h02
    c12 = h01 * h02 - h00 * h12
    c22 = h00 * h11 - h01 * h01
    det = h00 * c00 + h01 * c01 + h02 * c02
    if det <= 0 or det != parse_frac(dn["det_exact"]):
        raise AssertionError("Dual-Newton determinant mismatch")
    du = [
        qdiv(-(c00 * g[0] + c01 * g[1] + c02 * g[2]), det),
        qdiv(-(c01 * g[0] + c11 * g[1] + c12 * g[2]), det),
        qdiv(-(c02 * g[0] + c12 * g[1] + c22 * g[2]), det),
    ]
    if du != [parse_frac(p) for p in dn["step_du_exact"]]:
        raise AssertionError("Dual-Newton Cramer step mismatch")
    # Check H * du == -g
    res = [
        h00 * du[0] + h01 * du[1] + h02 * du[2] + g[0],
        h01 * du[0] + h11 * du[1] + h12 * du[2] + g[1],
        h02 * du[0] + h12 * du[1] + h22 * du[2] + g[2],
    ]
    if res != [Fraction(0), Fraction(0), Fraction(0)]:
        raise AssertionError("Cramer residual non-zero")
    desc = g[0] * du[0] + g[1] * du[1] + g[2] * du[2]
    if desc >= 0 or desc != parse_frac(dn["directional_deriv_exact"]):
        raise AssertionError("Dual-Newton strict descent failed")


def main() -> None:
    args = sys.argv[1:]
    ast_check = "--ast-zero-float" in args
    paths = [a for a in args if not a.startswith("--")]
    cert_path = pathlib.Path(paths[0]) if paths else (
        pathlib.Path(__file__).resolve().parents[2].joinpath("data", "mhc_certificates.json")
    )
    if ast_check:
        check_ast_zero_float(pathlib.Path(__file__).resolve())
    verify_certificates(cert_path)
    print(f"PYTHON VERIFIER PASS (zero-float{' + AST audited' if ast_check else ''}): {cert_path}")


if __name__ == "__main__":
    main()
