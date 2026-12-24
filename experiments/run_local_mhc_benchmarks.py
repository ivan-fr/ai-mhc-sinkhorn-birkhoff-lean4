#!/usr/bin/env python3
"""Reproducible CPU benchmarks & vector PDF figure generator for DeepSeek mHC Birkhoff-Sinkhorn study.

Generates:
  - data/mhc_cpu_empirical.json
  - paper/figures/fig1_birkhoff_contraction.pdf
  - paper/figures/fig2_sinkhorn20_blowup.pdf
  - paper/figures/fig3_bf16_fp8_hardware_drift.pdf
  - paper/figures/fig4_bvn24_newton_pareto.pdf
"""

import json
import pathlib
import time
from itertools import permutations

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[1]
FIG_DIR = ROOT / "paper" / "figures"
DATA_DIR = ROOT / "data"
FIG_DIR.mkdir(parents=True, exist_ok=True)
DATA_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 150,
    "savefig.bbox": "tight",
    "axes.grid": True,
    "grid.alpha": 0.25,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

# Exact S_4 permutation basis tensor P_S4 of shape (24, 4, 4)
S4_PERMS = list(permutations(range(4)))
P_S4 = np.zeros((24, 4, 4), dtype=np.float64)
for k, perm in enumerate(S4_PERMS):
    for i in range(4):
        P_S4[k, i, perm[i]] = 1.0
P_S4_FLAT = P_S4.reshape(24, 16)


def sinkhorn_batch(M0: np.ndarray, steps: int) -> np.ndarray:
    """DeepSeek mHC Eq. (9): M^(t) = T_r(T_c(M^(t-1)))."""
    M = M0.copy()
    for _ in range(steps):
        M = M / np.sum(M, axis=-2, keepdims=True)
        M = M / np.sum(M, axis=-1, keepdims=True)
    return M


def exp_shifted_batch(H: np.ndarray) -> np.ndarray:
    mx = np.max(H, axis=(-2, -1), keepdims=True)
    return np.exp(H - mx)


def amax_bwd_batch(M: np.ndarray) -> np.ndarray:
    return np.max(np.sum(np.abs(M), axis=-2), axis=-1)


def amax_fwd_batch(M: np.ndarray) -> np.ndarray:
    return np.max(np.sum(np.abs(M), axis=-1), axis=-1)


def matpow_batch(M: np.ndarray, L: int) -> np.ndarray:
    res = np.broadcast_to(np.eye(4, dtype=np.float64), M.shape).copy()
    base = M.copy()
    e = L
    while e > 0:
        if e & 1:
            res = res @ base
        e >>= 1
        if e > 0:
            base = base @ base
    return res


def bvn24_batch(W: np.ndarray) -> np.ndarray:
    """Zero-iteration exact Birkhoff-von Neumann parametrization over S_4 (shape (..., 24) -> (..., 4, 4))."""
    mx = np.max(W, axis=-1, keepdims=True)
    ex = np.exp(W - mx)
    alpha = ex / np.sum(ex, axis=-1, keepdims=True)
    return (alpha @ P_S4_FLAT).reshape(*W.shape[:-1], 4, 4)


def cramer_newton_batch(H: np.ndarray, newton_steps: int, polish_steps: int = 0, lam: float = 1e-7) -> np.ndarray:
    """Vectorized primal-scaling safeguarded 3x3 Cramer Dual-Newton-Sinkhorn."""
    # Column-shifted exp computed once
    mx = np.max(H, axis=-2, keepdims=True)
    K = np.exp(H - mx)  # (N, 4, 4)
    # 1-step Sinkhorn warmup for initial row scalings
    P0 = K / np.sum(K, axis=-2, keepdims=True)
    r0_all = np.sum(P0, axis=-1)  # (N, 4)
    a012 = np.clip(r0_all[:, 3:4] / np.maximum(r0_all[:, :3], 1e-30), 1e-12, 1e12)
    u = np.log(a012)  # (N, 3), gauge u_3 = 0

    def eval_dual(u_cur):
        a = np.concatenate([np.exp(u_cur), np.ones((u_cur.shape[0], 1), dtype=np.float64)], axis=-1)
        S = a[:, :, None] * K
        cs = np.sum(S, axis=-2, keepdims=True)  # (N, 1, 4)
        phi = np.sum(np.log(cs[:, 0, :]), axis=-1) - np.sum(u_cur, axis=-1)
        P = S / cs
        return phi, P

    cur_phi, cur_P = eval_dual(u)

    for _ in range(newton_steps):
        r = np.sum(cur_P, axis=-1)  # (N, 4)
        g0 = r[:, 0] - 1.0
        g1 = r[:, 1] - 1.0
        g2 = r[:, 2] - 1.0
        p0, p1, p2 = cur_P[:, 0, :], cur_P[:, 1, :], cur_P[:, 2, :]
        h00 = r[:, 0] - np.sum(p0 * p0, axis=-1) + lam
        h11 = r[:, 1] - np.sum(p1 * p1, axis=-1) + lam
        h22 = r[:, 2] - np.sum(p2 * p2, axis=-1) + lam
        h01 = -np.sum(p0 * p1, axis=-1)
        h02 = -np.sum(p0 * p2, axis=-1)
        h12 = -np.sum(p1 * p2, axis=-1)

        c00 = h11 * h22 - h12 * h12
        c01 = h02 * h12 - h01 * h22
        c02 = h01 * h12 - h02 * h11
        c11 = h00 * h22 - h02 * h02
        c12 = h01 * h02 - h00 * h12
        c22 = h00 * h11 - h01 * h01
        det = h00 * c00 + h01 * c01 + h02 * c02
        inv_det = 1.0 / det
        d0 = -(c00 * g0 + c01 * g1 + c02 * g2) * inv_det
        d1 = -(c01 * g0 + c11 * g1 + c12 * g2) * inv_det
        d2 = -(c02 * g0 + c12 * g1 + c22 * g2) * inv_det
        d = np.stack([d0, d1, d2], axis=-1)

        max_d = np.max(np.abs(d), axis=-1, keepdims=True)
        alpha = np.where(max_d > 12.0, 12.0 / np.maximum(max_d, 1e-30), 1.0)
        accepted = np.zeros(u.shape[0], dtype=bool)
        for _bt in range(4):
            nu = u + alpha * d
            nphi, nP = eval_dual(nu)
            ok = (~accepted) & (nphi <= cur_phi + 1e-15)
            u = np.where(ok[:, None], nu, u)
            cur_phi = np.where(ok, nphi, cur_phi)
            cur_P = np.where(ok[:, None, None], nP, cur_P)
            accepted = accepted | ok
            alpha = np.where(accepted[:, None], alpha, alpha * 0.5)
        if not np.all(accepted):
            # Exact Sinkhorn row fallback strictly decreases Phi(u)
            fb = ~accepted
            r_fb = np.sum(cur_P, axis=-1)
            lr3 = np.log(np.maximum(r_fb[:, 3:4], 1e-300))
            nu_fb = u - np.log(np.maximum(r_fb[:, :3], 1e-300)) + lr3
            nphi_fb, nP_fb = eval_dual(nu_fb)
            u = np.where(fb[:, None], nu_fb, u)
            cur_phi = np.where(fb, nphi_fb, cur_phi)
            cur_P = np.where(fb[:, None, None], nP_fb, cur_P)

    # Final exact row normalization (matching DeepSeek Eq. (9))
    P = cur_P / np.sum(cur_P, axis=-1, keepdims=True)
    if polish_steps > 0:
        P = sinkhorn_batch(P, polish_steps)
    return P


def birkhoff_bushell_col_ub(n: int, kappa: float, t: int) -> float:
    eta = ((kappa - 1.0) / (kappa + 1.0)) ** (2 * t - 1)
    s = (1.0 + eta) / (1.0 - eta)
    rho = s * s
    return n * rho / (rho + (n - 1))


def bf16_rne_f32(x: np.ndarray) -> np.ndarray:
    x32 = np.asarray(x, dtype=np.float32)
    u = x32.view(np.uint32)
    lsb = (u >> 16) & np.uint32(1)
    rounded = (u + np.uint32(0x7FFF) + lsb) & np.uint32(0xFFFF0000)
    return rounded.view(np.float32)


def fp8_e4m3fn_rne(x: np.ndarray) -> np.ndarray:
    """Exact IEEE-style FP8 E4M3FN quantization (positive values, min subnormal = 2^-9)."""
    # Build exact 127 nonnegative values (codes 0..126)
    vals = []
    for code in range(127):
        e = (code >> 3) & 0xF
        m = code & 0x7
        if e == 0:
            vals.append(m / 512.0)
        else:
            vals.append((1.0 + m / 8.0) * (2.0 ** (e - 7)))
    grid = np.array(vals, dtype=np.float64)
    flat = np.abs(x).ravel()
    idx_hi = np.searchsorted(grid, flat, side="left")
    idx_hi = np.clip(idx_hi, 1, len(grid) - 1)
    idx_lo = idx_hi - 1
    d_lo = np.abs(flat - grid[idx_lo])
    d_hi = np.abs(grid[idx_hi] - flat)
    choose_hi = (d_hi < d_lo) | ((d_hi == d_lo) & ((idx_hi % 2) == 0))
    out = np.where(choose_hi, grid[idx_hi], grid[idx_lo])
    out = np.where(flat <= 0.0, 0.0, out)
    out = np.where(flat >= grid[-1], grid[-1], out)
    return np.copysign(out.reshape(x.shape), x)


def run_all():
    results = {"schema_version": "1.0.2"}
    t_steps = list(range(1, 51))

    # ==================== Experiment 1: Contraction vs O(1/t) Phase Transition ====================
    u4_exact = np.array([[1, 0, 0, 0], [1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1]], dtype=np.float64)
    e16 = 2.0 ** (-16)
    u4_16 = np.where(u4_exact > 0.5, 1.0, e16)
    e18 = 2.0 ** (-18)
    b4_mask = np.array([[1, 0, 0, 0], [1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]], dtype=np.float64)
    b4_18 = np.where(b4_mask > 0.5, 1.0, e18)
    e20 = 2.0 ** (-20)
    b4_20 = np.where(b4_mask > 0.5, 1.0, e20)

    # Worst-case 2x2-block positive matrix with cross-ratio kappa = 4, 8
    bb_k4 = [birkhoff_bushell_col_ub(4, 4.0, t) - 1.0 for t in t_steps]
    bb_k8 = [birkhoff_bushell_col_ub(4, 8.0, t) - 1.0 for t in t_steps]

    def traj(M0):
        d1, g60 = [], []
        cur = M0.copy()
        for t in t_steps:
            cur = sinkhorn_batch(cur, 1)
            d1.append(float(amax_bwd_batch(cur) - 1.0))
            p60 = matpow_batch(cur, 60)
            g60.append(float(amax_bwd_batch(p60)))
        return d1, g60

    u4_d1, u4_g60 = traj(u4_exact)
    u416_d1, u416_g60 = traj(u4_16)
    b418_d1, b418_g60 = traj(b4_18)
    b420_d1, b420_g60 = traj(b4_20)

    results["exp1_contraction_vs_subexp"] = {
        "t_20": {
            "bb_k4_ub": birkhoff_bushell_col_ub(4, 4.0, 20),
            "bb_k8_ub": birkhoff_bushell_col_ub(4, 8.0, 20),
            "u4_exact_1layer": 1.0 + u4_d1[19],
            "u4_exact_60layer": u4_g60[19],
            "u4_16_1layer": 1.0 + u416_d1[19],
            "u4_16_60layer": u416_g60[19],
            "b4_18_1layer": 1.0 + b418_d1[19],
            "b4_18_60layer": b418_g60[19],
            "b4_20_1layer": 1.0 + b420_d1[19],
            "b4_20_60layer": b420_g60[19],
        }
    }

    # Plot Fig 1
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
    ax1.semilogy(t_steps, np.maximum(bb_k4, 1e-16), "--", lw=1.8, color="#1f77b4", label=r"Birkhoff-Bushell UB ($\kappa=4$)")
    ax1.semilogy(t_steps, np.maximum(bb_k8, 1e-16), "-.", lw=1.8, color="#2ca02c", label=r"Birkhoff-Bushell UB ($\kappa=8$)")
    ax1.semilogy(t_steps, u4_d1, "-", lw=2.0, color="#d62728", label=r"Star $U_4$ exact: $3/(4t+1)$")
    ax1.semilogy(t_steps, u416_d1, ":", lw=2.0, color="#ff7f0e", label=r"Positive $U_4(2^{-16})$")
    ax1.semilogy(t_steps, b420_d1, "-", lw=2.0, color="#9467bd", label=r"Positive $B_4(2^{-20})$")
    ax1.axvline(20, color="black", ls=":", lw=1.2, alpha=0.7)
    ax1.text(20.9, 1e-4, r"DeepSeek $t_{\max}=20$", fontsize=8.5, rotation=90, va="center")
    ax1.set_xlabel("Sinkhorn-Knopp iterations $t$")
    ax1.set_ylabel(r"1-layer backward defect $\|M^{(t)}\|_1 - 1$")
    ax1.set_title("Exponential Contraction vs. $O(1/t)$ Plateau")
    ax1.set_ylim(1e-16, 1.0)
    ax1.legend(loc="lower left", fontsize=8.2, frameon=True, framealpha=0.94)

    ax2.plot(t_steps, u4_g60, "-", lw=2.0, color="#d62728", label=r"Star $U_4$ (exact)")
    ax2.plot(t_steps, u416_g60, ":", lw=2.0, color="#ff7f0e", label=r"Positive $U_4(2^{-16})$")
    ax2.plot(t_steps, b418_g60, "--", lw=1.8, color="#8c564b", label=r"Positive $B_4(2^{-18})$")
    ax2.plot(t_steps, b420_g60, "-", lw=2.0, color="#9467bd", label=r"Positive $B_4(2^{-20})$")
    ax2.axhline(4.0, color="#333333", ls="--", lw=1.3, label=r"Universal ceiling $n=4$")
    ax2.axvline(20, color="black", ls=":", lw=1.2, alpha=0.7)
    ax2.scatter([20], [b420_g60[19]], color="#9467bd", s=40, zorder=5)
    ax2.annotate(f"{b420_g60[19]:.3f} (92.4% of ceil.)", xy=(20, b420_g60[19]),
                 xytext=(24, 3.40), arrowprops=dict(arrowstyle="->", lw=1.0), fontsize=8.5)
    ax2.set_xlabel("Sinkhorn-Knopp iterations $t$")
    ax2.set_ylabel(r"60-layer backward gain $\|(M^{(t)})^{60}\|_1$")
    ax2.set_title("60-Layer Composite Gain vs. Iterations $t$")
    ax2.set_ylim(0.9, 4.25)
    ax2.legend(loc="lower left", fontsize=8.0, frameon=True, framealpha=0.94)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_birkhoff_contraction.pdf")
    plt.close(fig)

    # ==================== Experiment 2: Exhaustive 2^16 Corner Scan & Depth L=1..60 ====================
    masks = np.arange(65536, dtype=np.uint32)
    bits = ((masks[:, None] >> np.arange(16, dtype=np.uint32)) & 1).reshape(65536, 4, 4).astype(np.float64)
    corner_scan = []
    B_vals = [2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0]
    for B in B_vals:
        lo_e = np.exp(-2.0 * B)
        M0_all = np.where(bits > 0.5, 1.0, lo_e)
        M20_all = sinkhorn_batch(M0_all, 20)
        b1 = amax_bwd_batch(M20_all)
        P60_all = matpow_batch(M20_all, 60)
        b60 = amax_bwd_batch(P60_all)
        i1 = int(np.argmax(b1))
        i60 = int(np.argmax(b60))
        corner_scan.append({
            "B": B,
            "Delta": 2.0 * B,
            "max_1layer_bwd": float(b1[i1]),
            "mask_1layer_hex": f"0x{i1:04x}",
            "max_60layer_bwd": float(b60[i60]),
            "mask_60layer_hex": f"0x{i60:04x}",
            "mask_60layer_1layer_bwd": float(b1[i60]),
        })
    results["exp2_exhaustive_65536_corners"] = corner_scan

    depths = list(range(1, 61))
    m20_u4 = sinkhorn_batch(u4_exact, 20)
    m20_u416 = sinkhorn_batch(u4_16, 20)
    m20_b418 = sinkhorn_batch(b4_18, 20)
    m20_b420 = sinkhorn_batch(b4_20, 20)
    # Also best corner at B=6 directly from exhaustive scan
    c6_rec = [r for r in corner_scan if abs(r["B"] - 6.0) < 1e-9][0]
    c6_int = int(c6_rec["mask_60layer_hex"], 16)
    c4_mask = (((c6_int >> np.arange(16)) & 1).reshape(4, 4)).astype(np.float64)
    m20_c4 = sinkhorn_batch(np.where(c4_mask > 0.5, 1.0, np.exp(-12.0)), 20)

    def depth_curve(M20):
        vals = []
        cur = np.eye(4, dtype=np.float64)
        for _ in depths:
            cur = cur @ M20
            vals.append(float(amax_bwd_batch(cur)))
        return vals

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
    ax1.plot(depths, depth_curve(m20_b420), "-", lw=2.0, color="#9467bd", label=r"$B_4(2^{-20})$ ($\Delta\approx 13.9$, cert. $>3.695$)")
    ax1.plot(depths, depth_curve(m20_c4), "-.", lw=1.8, color="#1f77b4",
             label=rf"Corner {c6_rec['mask_60layer_hex']} ($\Delta=12.0$, ${c6_rec['max_60layer_bwd']:.3f}$)")
    ax1.plot(depths, depth_curve(m20_b418), "--", lw=1.8, color="#8c564b", label=r"$B_4(2^{-18})$ ($\Delta\approx 12.5$, cert. $>3.322$)")
    ax1.plot(depths, depth_curve(m20_u4), "-", lw=1.8, color="#d62728", label=r"Star $U_4$ exact ($>2.576$)")
    ax1.plot(depths, depth_curve(m20_u416), ":", lw=2.0, color="#ff7f0e", label=r"$U_4(2^{-16})$ ($\Delta\approx 11.1$, cert. $>2.333$)")
    ax1.axhline(1.0, color="#2ca02c", lw=2.0, label=r"Exact Birkhoff / BvN-24 ($\equiv 1.0$)")
    ax1.axhline(4.0, color="#333333", ls="--", lw=1.2, label=r"Universal ceiling $n=4$")
    ax1.set_xlabel("Network depth $L$ (sublayers)")
    ax1.set_ylabel(r"Composite backward gain $\|(M^{(20)})^L\|_1$")
    ax1.set_title(r"Depth Accumulation under DeepSeek $t_{\max}=20$")
    ax1.set_ylim(0.85, 4.25)
    ax1.legend(loc="lower right", bbox_to_anchor=(0.99, 0.08), fontsize=7.4, frameon=True, framealpha=0.94)

    ax2.plot([r["Delta"] for r in corner_scan], [r["max_60layer_bwd"] for r in corner_scan],
             "o-", lw=2.0, color="#d62728", label=r"Exhaustive $\max_{2^{16}}$ 60-layer bwd")
    ax2.plot([r["Delta"] for r in corner_scan], [r["max_1layer_bwd"] for r in corner_scan],
             "s--", lw=1.8, color="#1f77b4", label=r"Exhaustive $\max_{2^{16}}$ 1-layer bwd")
    ax2.axhline(4.0, color="#333333", ls="--", lw=1.2, label=r"Universal ceiling $n=4$")
    ax2.set_xlabel(r"Logit spread $\Delta = 2B$ (entries in $[-B, B]$)")
    ax2.set_ylabel("Worst-case backward Amax gain")
    ax2.set_title(r"Exhaustive $2^{16}$-Corner Sweep ($t_{\max}=20$)")
    ax2.set_ylim(0.9, 4.25)
    ax2.legend(loc="center right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_sinkhorn20_blowup.pdf")
    plt.close(fig)

    # ==================== Experiment 3: Bit-Exact BF16 Drift (Models A, B1, B2, C) & FP8 Underflow Trap ====================
    # Symmetric circulant matrix with row [0x3f81, 0x3f93, 0x3f93, 0x3f93]
    a_bf = np.uint32(0x3F81 << 16).view(np.float32)
    b_bf = np.uint32(0x3F93 << 16).view(np.float32)
    M_bf_in = np.array([[a_bf, b_bf, b_bf, b_bf],
                        [b_bf, a_bf, b_bf, b_bf],
                        [b_bf, b_bf, a_bf, b_bf],
                        [b_bf, b_bf, b_bf, a_bf]], dtype=np.float32)
    # Model A: exact/FP32 row sum rounded once to BF16 RNE, then BF16 RNE division
    s_bf_A = bf16_rne_f32(np.sum(M_bf_in, axis=-1, keepdims=True))
    M_bf_A = bf16_rne_f32(M_bf_in / s_bf_A).astype(np.float64)
    bf16_model_a_curve = [float((1031.0 / 1024.0) ** L) for L in depths]
    bf16_exact_mat_curve = depth_curve(M_bf_A)
    assert abs(bf16_model_a_curve[-1] - bf16_exact_mat_curve[-1]) < 1e-12

    # Model B1: diagonal-first sequential BF16 RNE sum (every row starts with a_bf = 0x3f81)
    s_diag_first = bf16_rne_f32(bf16_rne_f32(bf16_rne_f32(a_bf + b_bf) + b_bf) + b_bf)
    M_bf_B1 = bf16_rne_f32(M_bf_in / s_diag_first).astype(np.float64)
    bf16_model_b1_curve = [float((1023.0 / 1024.0) ** L) for L in depths]
    assert abs(bf16_model_b1_curve[-1] - depth_curve(M_bf_B1)[-1]) < 1e-12

    # Model B2: fixed left-to-right column-order sequential BF16 RNE sum on the 4x4 circulant matrix
    s_bf_B2 = np.zeros((4, 1), dtype=np.float32)
    for i in range(4):
        acc = M_bf_in[i, 0]
        for j in range(1, 4):
            acc = bf16_rne_f32(acc + M_bf_in[i, j])
        s_bf_B2[i, 0] = acc
    M_bf_B2 = bf16_rne_f32(M_bf_in / s_bf_B2).astype(np.float64)
    expected_B2_num = np.array([
        [231, 264, 264, 264],
        [264, 231, 264, 264],
        [264, 264, 231, 264],
        [266, 266, 266, 233],
    ], dtype=np.float64)
    assert np.all(M_bf_B2 * 1024.0 == expected_B2_num), (M_bf_B2 * 1024.0)
    bf16_model_b2_fwd_curve, bf16_model_b2_bwd_curve = [], []
    cur_b2 = np.eye(4, dtype=np.float64)
    for _ in depths:
        cur_b2 = cur_b2 @ M_bf_B2
        bf16_model_b2_fwd_curve.append(float(amax_fwd_batch(cur_b2)))
        bf16_model_b2_bwd_curve.append(float(amax_bwd_batch(cur_b2)))

    # Model C: FP32 unrounded sum + FP32 RNE division (exact rational sum = 33554431/33554432)
    s_fp32 = np.sum(M_bf_in, axis=-1, keepdims=True)
    M_fp32_C = (M_bf_in / s_fp32).astype(np.float64)
    fp32_exact_row_sum = float(np.sum(M_fp32_C[0]))
    assert abs(fp32_exact_row_sum - (33554431.0 / 33554432.0)) < 1e-15

    # FP8 E4M3FN Delta=7 trap vs FP64 on A_adv(Delta=7): rows 0..2 = [0, -7, -7, -7], row 3 = [0, 0, 0, 0]
    H_trap = np.array([[0.0, -7.0, -7.0, -7.0],
                       [0.0, -7.0, -7.0, -7.0],
                       [0.0, -7.0, -7.0, -7.0],
                       [0.0, 0.0, 0.0, 0.0]], dtype=np.float64)
    M_fp64 = np.exp(H_trap)
    M_fp8 = fp8_e4m3fn_rne(np.exp(H_trap))  # flushes exp(-7) = 0.000912 < 1/1024 to exact 0.0!
    assert np.all(M_fp8[:3, 1:] == 0.0)
    t_trap = list(range(1, 41))
    trap_fp64, trap_fp8 = [], []
    cur64, cur8 = M_fp64.copy(), M_fp8.copy()
    for _ in t_trap:
        cur64 = sinkhorn_batch(cur64, 1)
        cur8 = sinkhorn_batch(cur8, 1)
        trap_fp64.append(float(amax_bwd_batch(cur64)))
        trap_fp8.append(float(amax_bwd_batch(cur8)))

    results["exp3_hardware_precision"] = {
        "bf16_row_sum_exact": 1031.0 / 1024.0,
        "bf16_60layer_gain": bf16_model_a_curve[-1],
        "bf16_model_b1_row_sum_exact": 1023.0 / 1024.0,
        "bf16_model_b1_60layer_gain": bf16_model_b1_curve[-1],
        "bf16_model_b2_row_sums": [float(x) for x in np.sum(M_bf_B2, axis=-1)],
        "bf16_model_b2_60layer_fwd": bf16_model_b2_fwd_curve[-1],
        "bf16_model_b2_60layer_bwd": bf16_model_b2_bwd_curve[-1],
        "fp32_model_c_exact_row_sum": fp32_exact_row_sum,
        "fp8_delta7_flushed_zeros": int(np.sum(M_fp8[:3, 1:] == 0.0)),
        "fp8_delta7_t20_bwd": trap_fp8[19],
        "fp64_delta7_t20_bwd": trap_fp64[19],
    }

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
    ax1.plot(depths, bf16_model_a_curve, "-", lw=2.2, color="#d62728",
             label=r"Model A (FP32 sum $\to$ BF16): $1.5050\times$")
    ax1.plot(depths, bf16_model_b2_fwd_curve, "-.", lw=2.0, color="#9467bd",
             label=r"Model B2 (fixed-order seq. BF16, fwd): $1.0663\times$")
    ax1.plot(depths, bf16_model_b2_bwd_curve, ":", lw=2.0, color="#1f77b4",
             label=r"Model B2 (fixed-order seq. BF16, bwd): $1.0603\times$")
    ax1.axhline(1.0, color="#2ca02c", ls="--", lw=1.6, label=r"Model C (FP32 sum/div): $\approx 1.0000\times$")
    ax1.plot(depths, bf16_model_b1_curve, "-", lw=1.9, color="#ff7f0e",
             label=r"Model B1 (diag-first seq. BF16): $0.9431\times$")
    ax1.scatter([60], [bf16_model_a_curve[-1]], color="#d62728", s=36, zorder=5)
    ax1.scatter([60], [bf16_model_b2_fwd_curve[-1]], color="#9467bd", s=32, zorder=5)
    ax1.scatter([60], [bf16_model_b1_curve[-1]], color="#ff7f0e", s=32, zorder=5)
    ax1.annotate(f"{bf16_model_a_curve[-1]:.4f}", xy=(60, bf16_model_a_curve[-1]),
                 xytext=(48, 1.46), arrowprops=dict(arrowstyle="->", lw=0.9), fontsize=8.4, color="#d62728")
    ax1.annotate(f"{bf16_model_b2_fwd_curve[-1]:.4f}", xy=(60, bf16_model_b2_fwd_curve[-1]),
                 xytext=(46, 1.13), arrowprops=dict(arrowstyle="->", lw=0.9), fontsize=8.4, color="#9467bd")
    ax1.annotate(f"{bf16_model_b1_curve[-1]:.4f}", xy=(60, bf16_model_b1_curve[-1]),
                 xytext=(46, 0.905), arrowprops=dict(arrowstyle="->", lw=0.9), fontsize=8.4, color="#cc6600")
    ax1.set_xlabel("Network depth $L$ (identical $\\mathcal{T}_r$-normalized layers)")
    ax1.set_ylabel(r"Exact $L$-layer Amax gain $\|(H_{\mathrm{bf16}})^L\|$")
    ax1.set_title("Benign Circulant BF16 Drift: Order Sensitivity")
    ax1.set_ylim(0.88, 1.58)
    ax1.legend(loc="upper left", fontsize=7.5, frameon=True, framealpha=0.94)

    ax2.plot(t_trap, trap_fp8, "-", lw=2.2, color="#d62728", label=r"FP8 E4M3FN ($\Delta=7$): trapped $> 3.0$")
    ax2.plot(t_trap, trap_fp64, "--", lw=2.0, color="#1f77b4", label=r"FP64 ($\Delta=7$): converges toward $1.0$")
    ax2.axhline(3.0, color="#333333", ls=":", lw=1.4, label=r"Certified permanent trap floor $= 3.0$")
    ax2.set_xlabel("Sinkhorn-Knopp iterations $t$")
    ax2.set_ylabel(r"1-layer backward Amax gain $\|M^{(t)}\|_1$")
    ax2.set_title(r"FP8 E4M3FN Underflow Trap at $\Delta=7$ ($e^{-7} < 2^{-10}$)")
    ax2.set_ylim(0.9, 3.35)
    ax2.legend(loc="center right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_bf16_fp8_hardware_drift.pdf")
    plt.close(fig)

    # ==================== Experiment 4: 32,768-Matrix Vectorized Pareto Benchmark ====================
    N = 32768
    rng = np.random.default_rng(20261224)
    H_rand = rng.uniform(-8.0, 8.0, size=(N, 4, 4))
    W_rand = rng.uniform(-8.0, 8.0, size=(N, 24))

    methods = [
        ("Sinkhorn-5", lambda: sinkhorn_batch(exp_shifted_batch(H_rand), 5)),
        ("Sinkhorn-10", lambda: sinkhorn_batch(exp_shifted_batch(H_rand), 10)),
        ("Sinkhorn-20 (mHC)", lambda: sinkhorn_batch(exp_shifted_batch(H_rand), 20)),
        ("Sinkhorn-50", lambda: sinkhorn_batch(exp_shifted_batch(H_rand), 50)),
        ("Cramer-Newton-4", lambda: cramer_newton_batch(H_rand, 4, 0, 1e-7)),
        ("Cramer-Newton-6", lambda: cramer_newton_batch(H_rand, 6, 0, 1e-7)),
        ("Hybrid-CN6+1", lambda: cramer_newton_batch(H_rand, 6, 1, 1e-7)),
        ("BvN-24 (0-iter)", lambda: bvn24_batch(W_rand)),
    ]

    pareto = []
    err_curves = {}
    for name, fn in methods:
        # Warmup + 3 timed runs
        _ = fn()
        times_ms = []
        out = None
        for _ in range(3):
            t0 = time.perf_counter()
            out = fn()
            times_ms.append((time.perf_counter() - t0) * 1000.0)
        bwd_err = np.abs(amax_bwd_batch(out) - 1.0)
        fwd_err = np.abs(amax_fwd_batch(out) - 1.0)
        tot_err = np.maximum(bwd_err, fwd_err)
        p60_bwd = amax_bwd_batch(matpow_batch(out[:4096], 60))
        rec = {
            "method": name,
            "n_matrices": N,
            "time_ms_median": float(np.median(times_ms)),
            "err_median": float(np.median(tot_err)),
            "err_p95": float(np.quantile(tot_err, 0.95)),
            "err_p99": float(np.quantile(tot_err, 0.99)),
            "err_max": float(np.max(tot_err)),
            "bwd_60layer_p99_4k": float(np.quantile(p60_bwd, 0.99)),
            "bwd_60layer_max_4k": float(np.max(p60_bwd)),
        }
        pareto.append(rec)
        err_curves[name] = np.sort(tot_err)
        print(f"  {name:18s} | {rec['time_ms_median']:6.2f} ms | med={rec['err_median']:.2e} | "
              f"p95={rec['err_p95']:.2e} | p99={rec['err_p99']:.2e} | max={rec['err_max']:.2e} | "
              f"L60_max={rec['bwd_60layer_max_4k']:.4f}")

    # Adversarial comparison on B4(2^-20) in log-space
    H_adv = np.where(b4_mask > 0.5, 0.0, -20.0 * np.log(2.0))[None, :, :]
    adv_sk20 = sinkhorn_batch(exp_shifted_batch(H_adv), 20)[0]
    adv_cn6 = cramer_newton_batch(H_adv, 6, 1, 1e-7)[0]
    results["exp4_pareto_32k"] = pareto
    results["exp4_adversarial_b4_20"] = {
        "sinkhorn20_1layer_bwd": float(amax_bwd_batch(adv_sk20)),
        "sinkhorn20_60layer_bwd": float(amax_bwd_batch(matpow_batch(adv_sk20, 60))),
        "hybrid_cn6_1layer_bwd": float(amax_bwd_batch(adv_cn6)),
        "hybrid_cn6_60layer_bwd": float(amax_bwd_batch(matpow_batch(adv_cn6, 60))),
    }

    # Plot Fig 4
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.1))
    sk_pts = [r for r in pareto if r["method"].startswith("Sinkhorn")]
    cn_pts = [r for r in pareto if "Newton" in r["method"] or "CN" in r["method"]]
    bv_pt = [r for r in pareto if "BvN-24" in r["method"]][0]

    ax1.loglog([r["time_ms_median"] for r in sk_pts], [max(r["err_median"], 1e-16) for r in sk_pts],
               "o-", lw=2.0, color="#d62728", label="Sinkhorn-Knopp (5, 10, 20, 50)")
    ax1.loglog([r["time_ms_median"] for r in cn_pts], [max(r["err_median"], 1e-16) for r in cn_pts],
               "s-", lw=2.0, color="#1f77b4", label="Cramer Dual-Newton (4, 6, Hybrid 6+1)")
    ax1.scatter([bv_pt["time_ms_median"]], [max(bv_pt["err_median"], 1e-16)],
                marker="*", s=180, color="#2ca02c", zorder=6, label="BvN-24 (0-iter, exact)")
    for r in [sk_pts[2], cn_pts[2], bv_pt]:
        off = (6, 8) if "Sinkhorn" in r["method"] else ((-78, 12) if "Hybrid" in r["method"] else (8, 8))
        ax1.annotate(r["method"], (r["time_ms_median"], max(r["err_median"], 1e-16)),
                     xytext=off, textcoords="offset points", fontsize=8.2)
    ax1.set_xlabel("Vectorized NumPy latency for 32,768 matrices (ms)")
    ax1.set_ylabel(r"Median Birkhoff error $\max(|\mathrm{fwd}-1|, |\mathrm{bwd}-1|)$")
    ax1.set_title(r"Accuracy-Latency Pareto Frontier ($\Delta \leq 16$)")
    ax1.set_ylim(1e-17, 1.0)
    ax1.legend(loc="center left", fontsize=8.0, frameon=True, framealpha=0.94)

    qs = np.linspace(0.01, 0.999, 400)
    for name, col, ls in [
        ("Sinkhorn-20 (mHC)", "#d62728", "-"),
        ("Sinkhorn-50", "#ff7f0e", "--"),
        ("Cramer-Newton-6", "#1f77b4", "-."),
        ("Hybrid-CN6+1", "#9467bd", "-"),
        ("BvN-24 (0-iter)", "#2ca02c", "-"),
    ]:
        arr = err_curves[name]
        idx = np.clip((qs * len(arr)).astype(int), 0, len(arr) - 1)
        ax2.semilogy(qs * 100.0, np.maximum(arr[idx], 1e-16), ls, lw=2.0, color=col, label=name)
    ax2.set_xlabel("Empirical quantile across 32,768 matrices (%)")
    ax2.set_ylabel("Birkhoff defect (log scale)")
    ax2.set_title(r"Quantile Distribution of 1-Layer Error ($U[-8, 8]$)")
    ax2.set_ylim(1e-17, 1.0)
    ax2.legend(loc="center right", bbox_to_anchor=(0.98, 0.42), fontsize=8.0, frameon=True, framealpha=0.94)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig4_bvn24_newton_pareto.pdf")
    plt.close(fig)

    out_json = DATA_DIR / "mhc_cpu_empirical.json"
    out_json.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Saved {out_json} and 4 vector PDF figures in {FIG_DIR}")


if __name__ == "__main__":
    run_all()
