#!/usr/bin/env python3
"""Generate publication-grade Figure 5 from data/mhc_gpu_blackwell_results.json."""

import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main() -> None:
    root = pathlib.Path(__file__).resolve().parents[1]
    data_path = root / "data" / "mhc_gpu_blackwell_results.json"
    fig_path = root / "paper" / "figures" / "fig5_blackwell_gpu_eval.pdf"
    d = json.loads(data_path.read_text(encoding="utf-8"))

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.labelsize": 10,
        "axes.titlesize": 10.5,
        "legend.fontsize": 8.0,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.alpha": 0.25,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.1))

    # Left panel: Isolated Blackwell GPU kernel latency (fwd vs fwd+bwd, compiled vs eager BvN-24)
    kmethods = d["gpu_kernel_benchmark"]["methods"]
    labels = ["Sinkhorn-20\n(mHC)", "Cramer-\nNewton-6", "Hybrid-\nCN6+1", "BvN-24\n(0-iter)"]
    eager_fb = [m["fwd_bwd_ms_median"] for m in kmethods]
    comp_fb = [m["compiled_fwd_bwd_ms_median"] for m in kmethods]
    best_fwd = [min(m["fwd_ms_median"], m["compiled_fwd_ms_median"]) for m in kmethods]
    best_fb = [min(m["fwd_bwd_ms_median"], m["compiled_fwd_bwd_ms_median"]) for m in kmethods]

    x = np.arange(len(labels))
    w = 0.34
    bars1 = ax1.bar(x - w / 2, best_fwd, width=w, color="#1f77b4", label="Best GPU Forward (ms)")
    bars2 = ax1.bar(x + w / 2, best_fb, width=w, color="#d62728", label="Best GPU Fwd+Bwd (ms)")
    ax1.set_yscale("log")
    ax1.set_ylim(0.015, 18.0)
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels)
    ax1.set_ylabel("Blackwell GPU latency for 32,768 matrices (ms)")
    ax1.set_title("Isolated RTX PRO 6000 Kernel Latency (FP32)")
    for b, val in zip(bars1, best_fwd):
        ax1.text(b.get_x() + b.get_width() / 2, val * 1.18, f"{val:.3f}", ha="center", va="bottom", fontsize=7.8)
    for b, val in zip(bars2, best_fb):
        ax1.text(b.get_x() + b.get_width() / 2, val * 1.18, f"{val:.3f}", ha="center", va="bottom", fontsize=7.8)
    ax1.annotate("9.7x faster fwd\n4.2x faster fwd+bwd", xy=(3 - w / 2, best_fwd[3] * 1.7),
                 xytext=(2.32, 0.095), arrowprops=dict(arrowstyle="->", lw=1.0, color="#1a7a1a"),
                 fontsize=7.8, color="#1a7a1a", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#1a7a1a", alpha=0.9, lw=0.7))
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94)

    # Right panel: 3-seed matched-LR FineWeb-10B GPT validation loss (60 sublayers, 75M params)
    # Show all 5 modes honestly with per-seed dots + mean +/- std error bars + comp_bwd annotation
    mode_order = ["resnet", "hc", "sinkhorn20", "newton6", "bvn24"]
    mode_labels = ["ResNet\n(1-stream)", "HC\n(unconstr.)", "Sinkhorn-20\n(mHC)", "Hybrid-\nCN6+1", "BvN-24\n(0-iter)"]
    colors = ["#7f7f7f", "#ff7f0e", "#d62728", "#1f77b4", "#2ca02c"]
    summ = d["summary_by_mode"]
    runs = d["runs"]

    xs = np.arange(len(mode_order))
    means = [summ[m]["val_loss_mean"] for m in mode_order]
    stds = [summ[m]["val_loss_std"] for m in mode_order]

    ax2.bar(xs, means, width=0.52, color=colors, alpha=0.80, edgecolor="#222222", linewidth=0.7)
    ax2.errorbar(xs, means, yerr=stds, fmt="none", ecolor="black", elinewidth=1.3, capsize=4, zorder=5)
    for idx, m in enumerate(mode_order):
        seed_vals = [r["final_val_loss"] for r in runs if r["mode"] == m]
        offsets = np.linspace(-0.12, 0.12, len(seed_vals))
        ax2.scatter(idx + offsets, seed_vals, color="black", s=18, zorder=6)

    ax2.set_ylim(5.74, 6.075)
    ax2.set_xlim(-0.55, 4.70)
    ax2.set_xticks(xs)
    ax2.set_xticklabels(mode_labels)
    ax2.set_ylabel("FineWeb-10B validation loss (lower is better)")
    ax2.set_title(r"3-Seed Matched-LR GPT ($L=60$ sublayers, 16.4M tok)")
    ax2.text(1, 5.838, "60L bwd:\n4,460x!", ha="center", va="bottom", fontsize=7.8,
             color="#b34700", fontweight="bold")
    ax2.text(2, 6.017, "5.991\n(def 3.7e-4)", ha="center", va="bottom", fontsize=7.6, color="#991111")
    ax2.text(3, 6.012, "5.982\n(def 4.5e-7)", ha="center", va="bottom", fontsize=7.6, color="#114488")
    ax2.text(4, 5.963, "5.946\n(-0.045 vs mHC)", ha="center", va="bottom", fontsize=7.8,
             color="#1a7a1a", fontweight="bold")
    ax2.text(0, 5.951, "5.937", ha="center", va="bottom", fontsize=7.8, color="#444444")

    fig.tight_layout()
    fig.savefig(fig_path)
    plt.close(fig)
    print(f"Saved {fig_path}")


if __name__ == "__main__":
    main()
