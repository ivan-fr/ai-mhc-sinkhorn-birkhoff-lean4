# Exact Birkhoff–Sinkhorn Contraction, Hardware Drift Counterexamples, and Zero-Iteration Projection for DeepSeek mHC

**Author:** Ivan Bešević (*Independent Researcher*)  
**Version:** `1.0.0` (December 24, 2026)  
**Paper:** [paper/MHC_Birkhoff_Sinkhorn_Lean4.pdf](paper/MHC_Birkhoff_Sinkhorn_Lean4.pdf) ([LaTeX source](paper/MHC_Birkhoff_Sinkhorn_Lean4.tex))

A pure-kernel, **zero-Mathlib Lean 4.37.0** formalization and multi-language zero-float verification suite analyzing **DeepSeek's Manifold-Constrained Hyper-Connections (mHC)** (`arXiv:2512.24880v2`: expansion rate $n = 4$, Sinkhorn–Knopp iteration $M^{(t)} = \mathcal{T}_r(\mathcal{T}_c(M^{(t-1)}))$ with $t_{\max} = 20$ over $L = 60$ sublayers).

---

## Key Results

### 1. Pure-Kernel Lean 4.37.0 Theorems (`254` Audited Public Theorems)
All proofs hold over an **arbitrary linearly ordered field** `OrderedField K` (inhabited non-vacuously by `QField : OrderedField QRat`), with **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**.

| Module | Public Theorems | Role | Core Certified Results |
|---|---:|---|---|
| `MHCCert/BirkhoffNorms.lean` | 44 | Domain | Closure of $\mathcal{B}_n$ under products/powers, Schur test $\|Mx\|_2^2 \le RC\|x\|_2^2$, $\ell_2$-nonexpansiveness, universal ceiling $\|(M)^L\|_1 \le n$, unconditional `BvN-24` exactness |
| `MHCCert/SinkhornExact.lean` | 62 | Domain | Pure-algebraic Birkhoff–Bushell contraction, certified $(\kappa, t) = (4, 20)$ & $(8, 20)$, exact $O(1/t)$ Star closed form ($28/27$, $> 2.576$), universally sound $2^{64}$-dyadic interval checkers |
| `MHCCert/WitnessTables.lean` | 3 | Domain | Strictly positive $t_{\max}=20$ counterexamples $U_4(2^{-16})$, $B_4(2^{-18})$, $B_4(2^{-20})$ |
| `MHCCert/DualNewton.lean` | 11 | Domain | Exact $24$-square identity for $3\times 3$ reduced dual Hessian, Sylvester $\det > 0$, exact Cramer solve, strict descent $g^\top \Delta u < 0$ |
| `MHCCert/HardwarePrecision.lean` | 17 | Domain | Bit-exact BF16 RNE benign drift ($1031/1024$, $60\text{L} > 1.5049$), FP8 E4M3FN $\Delta = 7$ & BF16 $\Delta = 89$ underflow thresholds, permanent Sinkhorn trap $> 3$ for all $t \ge 0$ |
| **Domain Subtotal** | **137** | **Domain** | |
| `MHCCert/OrderedField.lean` | 117 | Foundation | Zero-Mathlib `OrderedField K`, exact rational `QRat`, `QField` inhabitant |
| **Total Audited (`Audit.lean`)** | **254** | **Exact Set Match** | `59` zero-axiom theorems, `195` standard axioms (`propext`, `Classical.choice`, `Quot.sound`) |

### 2. Certified Positive-Regime Contraction vs. Near-Boundary Counterexamples ($n = 4, t_{\max} = 20, L = 60$)

- **Universal Row-Stochastic Ceiling (`rowStochastic_pow_n_ceiling`):** Because DeepSeek's Eq. (9) ends with $\mathcal{T}_r$, every iterate $M^{(t)}$ is row-stochastic, so $\|(M^{(t)})^L\|_1 \le 4$ and $\|(M^{(t)})^L x\|_2^2 \le 4\|x\|_2^2$ unconditionally for all $L \ge 0$ (ruling out unbounded $3000\times$ HC blowup).
- **Benign Exponential Contraction (`sinkhornIter_birkhoff_bushell_exact`):** Under cross-ratio bound $\kappa^2$, backward gain contracts at rate $\bigl((\kappa-1)/(\kappa+1)\bigr)^{2t-1}$, certifying $\|M^{(20)}\|_1 \le 1.00000001$ ($\kappa = 4$) and $\le 1.0002$ ($\kappa = 8$).
- **Certified Strictly Positive $t_{\max}=20$ Counterexamples (`WitnessTables.lean`):**

| Matrix | Strictly Positive? | Logit Spread $\Delta$ | Certified 1-Layer $\|M^{(20)}\|_1$ | Certified 60-Layer $\|(M^{(20)})^{60}\|_1$ | % of $n=4$ Ceiling |
|---|:---:|---:|---:|---:|---:|
| Star $U_4$ (boundary) | No (zeros) | $\infty$ | $= 28/27 \approx 1.037037$ | $> 2.576$ | $64.4\%$ |
| $U_4(2^{-16})$ | **Yes** | $16\ln 2 \approx 11.09$ | $> 1.034635$ | $> 2.3334$ | $58.3\%$ |
| $B_4(2^{-18})$ | **Yes** | $18\ln 2 \approx 12.48$ | $> 1.072893$ | $> 3.3228$ | $83.1\%$ |
| $B_4(2^{-20})$ | **Yes** | $20\ln 2 \approx 13.86$ | $> 1.076060$ | **$> 3.6952$** | **$92.4\%$** |

### 3. Bit-Exact Hardware Failure Modes (`HardwarePrecision.lean`)

- **Benign BF16 RNE Row-Normalization Drift:** Symmetric circulant rows `[0x3f81, 0x3f93, 0x3f93, 0x3f93]` (`[129/128, 147/128, ...]`, condition ratio `1.14`) sum to `0x408e` (`71/16`) and normalize to `[0x3e69, 0x3e85, 0x3e85, 0x3e85]` with exact row and column sum `1031/1024`, giving $60$-layer amplification **$> 1.5049\times$** in both forward and backward passes.
- **FP8 E4M3FN ($\Delta = 7$) & BF16 ($\Delta = 89$) Underflow Trap:** At $\Delta = 7$, $e^{-7} < 1/1024$ flushes to exact $0$ in FP8 E4M3FN (`min_pos = 1/512`), producing an algebraic invariant that permanently traps $\|M^{(t)}\|_1 > 3$ for **all** $t \ge 0$ (whereas FP64 converges to $1.0$).

### 4. Reproducible CPU Empirical Benchmarks (`data/mhc_cpu_empirical.json`)

- **Exhaustive $2^{16}$-Corner Sweep ($\widetilde{H} \in \{-B,+B\}^{4\times 4}$, $t_{\max}=20$):** Worst-case $60$-layer backward gain rises from $1.1416$ ($\Delta=4$) to $2.1420$ ($\Delta=8$), $3.4373$ ($\Delta=12$, corner `0xc4b3`), $3.8238$ ($\Delta=16$), and $3.8414$ ($\Delta=20$, $96.0\%$ of the $n=4$ ceiling).
- **32,768-Matrix Vectorized Pareto Benchmark ($U[-8, 8]$, FP64, seed `20261224`):**

| Method | Time (ms) | Med. Err | p95 Err | p99 Err | Max Err | 60L p99 | 60L Max |
|---|---:|---:|---:|---:|---:|---:|---:|
| Sinkhorn-5 | 14.02 | `8.56e-2` | `3.04e-1` | `5.31e-1` | `9.89e-1` | 3.7407 | 3.9692 |
| Sinkhorn-10 | 25.59 | `2.56e-2` | `8.95e-2` | `1.25e-1` | `4.49e-1` | 3.0566 | 3.8082 |
| Sinkhorn-20 (mHC) | 49.60 | `4.91e-3` | `3.43e-2` | `4.56e-2` | `7.59e-2` | 2.2499 | 3.0154 |
| Sinkhorn-50 | 122.20 | `9.49e-5` | `1.01e-2` | `1.47e-2` | `2.53e-2` | 1.5164 | 1.9888 |
| Cramer-Newton-4 | 83.03 | `1.98e-9` | `8.74e-4` | `1.12e-2` | `5.33e-1` | 1.0640 | 2.0995 |
| Cramer-Newton-6 | 125.88 | `2.22e-16` | `3.72e-10` | `1.10e-6` | `3.76e-1` | 1.0000 | 1.3016 |
| Hybrid-CN6+1 | 128.98 | `2.22e-16` | `2.81e-10` | `8.24e-7` | `1.71e-1` | 1.0000 | 1.1191 |
| **BvN-24 (0-iter)** | **2.58** | **`0.00`** | **`2.22e-16`** | **`4.44e-16`** | **`4.44e-16`** | **1.0000** | **1.0000** |

On the certified adversarial witness $B_4(2^{-20})$, `Hybrid-CN6+1` reduces $60$-layer backward gain from `3.695243` to `1.000000000104`.

### 5. Blackwell GPU Evaluation (`data/mhc_gpu_blackwell_results.json`)

Executed on an **NVIDIA RTX PRO 6000 Blackwell Workstation Edition** (96 GB VRAM, PyTorch `2.8.0+cu128`, IEEE FP32 inside all mixing projections):

- **Isolated FP32 GPU Kernel Benchmark (`32,768` matrices, $U[-8,8]$, CUDA events):**

| Method | Eager fwd | Eager fwd+bwd | `torch.compile` fwd | `torch.compile` fwd+bwd | Med. Err | p99 Err | 60L Max |
|---|---:|---:|---:|---:|---:|---:|---:|
| Sinkhorn-20 (mHC) | 0.636 ms | 2.581 ms | 0.261 ms | 1.290 ms | `6.91e-3` | `4.90e-2` | 2.9574 |
| Cramer-Newton-6 | 4.175 ms | 20.051 ms | 0.365 ms | 2.696 ms | `8.82e-8` | `2.68e-5` | 1.1732 |
| Hybrid-CN6+1 | 4.221 ms | 19.593 ms | 0.376 ms | 2.806 ms | `7.65e-8` | `1.68e-5` | 1.1726 |
| **BvN-24 (0-iter)** | **0.027 ms** | **0.310 ms** | 0.066 ms | 0.548 ms | **`7.08e-8`** | **`1.78e-7`** | **1.0000** |

`BvN-24` is **9.7× faster** in forward and **4.2× faster** in forward+backward than `torch.compile`-fused `Sinkhorn-20` on Blackwell. On the certified adversarial witness $B_4(2^{-20})$ in FP32, `Hybrid-CN6+1` cuts $60$-layer backward gain from `3.695240` to `1.0000033`.

- **Controlled 3-Seed Matched-LR FineWeb-10B GPT (`L = 60` sublayers, `30` layers, `~75M` params, `500` steps × `32,768` tok/step = `16.384M` tokens/run, pinned `kjj0/fineweb10B-gpt2` commit `889765ea1f903759787add96995d81171b632d0c`, matched step-0 mixing matrix `diag = 0.9479`):**

| Method | Params | Val Loss (3 seeds) | End-to-End tok/s | Max 1L Defect | 60L Bwd Max | Max Spread $\Delta$ |
|---|---:|---:|---:|---:|---:|---:|
| ResNet (1-stream) | 72.62M | `5.9367 ± 0.0081` | 195,771 | `0.00` | 1.0000 | 0.00 |
| HC (unconstrained) | 74.83M | `5.8131 ± 0.0142` | 42,850 | `2.68` | **4,459.95** | 1.74 |
| Sinkhorn-20 (mHC) | 74.83M | `5.9910 ± 0.0183` | 41,779 | `3.71e-4` | 1.0009 | 4.13 |
| Hybrid-CN6+1 | 74.83M | `5.9820 ± 0.0238` | 41,403 | `4.51e-7` | 1.0000 | 4.47 |
| **BvN-24 (0-iter)** | 75.57M | **`5.9459 ± 0.0088`** | **42,458** | **`3.20e-7`** | **1.0000** | 5.95 |

**Honest Scope Notes:**
- `BvN-24` outperforms `Sinkhorn-20` on **all 3/3 seeds** (`5.9403` vs `6.0114`, `5.9560` vs `5.9859`, `5.9413` vs `5.9758`; mean `-0.0451`, `> 2.4σ`) with half the seed std (`0.0088` vs `0.0183`) and `1,160×` tighter Birkhoff defect; it adds `+0.99%` parameters (`+737,760` from 24 vs 16 mixing logits) and targets $n = 4$ / small $n$ ($n!$).
- `Hybrid-CN6+1` is a drop-in $16$-logit solver matching `Sinkhorn-20` loss and throughput (within `0.9%`) with `820×` tighter Birkhoff defect in training, though on the rarest extreme $U[-8,8]$ samples $6$ damped Newton steps leave a tail max defect of `0.171` (`60L` max `1.1191` CPU / `1.1726` FP32 GPU).
- Unconstrained `HC` achieves the lowest $500$-step validation loss (`5.8131`) while exhibiting `644×` / `1,662×` / `4,460×` $60$-sublayer backward gain explosion across the 3 seeds; $1$-stream `ResNet` (`5.9367`) remains within $1\sigma$ of `BvN-24` at this $16.38\text{M}$-token short horizon.

---

## Independent Verification & Reproduction

```bash
# 1. Lean 4.37.0 clean build & 254/254 axiom audit
cd lean && lake build MHCCert && lake env lean MHCCert/Audit.lean && cd ..

# 2. Verify SHA-256 data integrity
(cd data && shasum -a 256 -c SHA256SUMS.txt)

# 3. Independent zero-float rational verifiers (Python AST, strict ISO C99, Julia)
python3 verifiers/python/verify_mhc_certs.py --ast-zero-float
cc -std=c99 -Wall -Wextra -Wpedantic -pedantic-errors -Werror -O2 \
  -o /tmp/verify_mhc_certs verifiers/c99/verify_mhc_certs.c
/tmp/verify_mhc_certs data/mhc_certificates.json
julia verifiers/julia/verify_mhc_certs.jl

# 4. 14-case negative tamper falsifiability suite (Python + ISO C99)
python3 verifiers/python/test_negative_tamper.py

# 5. Reproduce CPU empirical benchmarks & Figures 1-4
python3 experiments/run_local_mhc_benchmarks.py

# 6. Reproduce Blackwell GPU benchmark (3 seeds, 60 sublayers) & Figure 5
python3 experiments/eval_fineweb_mhc_gpt.py --steps 500 --warmup 50 --batch-size 64 --seq-len 512 --d-model 384 --n-layers 30 --n-heads 6 --lr 6e-4 --val-batches 24 --seeds 42 137 2026 --out data/mhc_gpu_blackwell_results.json
python3 experiments/plot_gpu_results.py
```

---

## Repository Structure

```text
├── lean/
│   ├── lakefile.toml
│   ├── lean-toolchain               # leanprover/lean4:v4.37.0
│   └── MHCCert/
│       ├── OrderedField.lean        # 117 foundational theorems (zero Mathlib)
│       ├── BirkhoffNorms.lean       # 44 theorems (closure, Schur l2, ceiling, BvN-24)
│       ├── SinkhornExact.lean       # 62 theorems (Birkhoff-Bushell, U_n, dyadic soundness)
│       ├── WitnessTables.lean       # 3 certified strictly positive t=20 witnesses
│       ├── DualNewton.lean          # 11 theorems (24-square Hessian, Cramer descent)
│       ├── HardwarePrecision.lean   # 17 theorems (BF16 RNE drift, FP8/BF16 traps)
│       └── Audit.lean               # #print axioms on all 254 public theorems
├── data/
│   ├── mhc_certificates.json         # Zero-float exact rational certificate manifest
│   ├── mhc_cpu_empirical.json        # Reproducible CPU benchmark results
│   ├── mhc_gpu_blackwell_results.json # 3-seed RTX PRO 6000 Blackwell GPU results
│   └── SHA256SUMS.txt                # SHA-256 checksums
├── verifiers/
│   ├── python/verify_mhc_certs.py    # Zero-float Python verifier (--ast-zero-float)
│   ├── python/test_negative_tamper.py # 14/14 tamper rejection suite (Python + C99)
│   ├── c99/verify_mhc_certs.c        # Strict ISO C99 verifier (no floats, no __int128)
│   └── julia/verify_mhc_certs.jl     # Pure Julia stdlib Rational{BigInt} verifier
├── experiments/
│   ├── run_local_mhc_benchmarks.py   # Reproducible CPU experiments & Figures 1-4
│   ├── eval_fineweb_mhc_gpt.py       # Pinned 3-seed matched-LR FineWeb-10B GPU benchmark
│   └── plot_gpu_results.py           # Generates Figure 5 from Blackwell GPU JSON
├── paper/
│   ├── MHC_Birkhoff_Sinkhorn_Lean4.tex
│   ├── MHC_Birkhoff_Sinkhorn_Lean4.pdf
│   └── figures/fig1..5.pdf
├── .github/workflows/ci.yml
├── CITATION.cff
└── LICENSE
```

## License

MIT License — see [LICENSE](LICENSE).
