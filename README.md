# Exact Birkhoff–Sinkhorn Contraction, Hardware Drift Counterexamples, and Zero-Iteration Birkhoff–von Neumann Parametrization for DeepSeek mHC

**Author:** Ivan Bešević (*Independent Researcher*)  
**Version:** `1.0.1` (December 24, 2026)  
**Paper:** [paper/MHC_Birkhoff_Sinkhorn_Lean4.pdf](paper/MHC_Birkhoff_Sinkhorn_Lean4.pdf) ([LaTeX source](paper/MHC_Birkhoff_Sinkhorn_Lean4.tex))

A pure-kernel, **zero-Mathlib Lean 4.37.0** formalization and multi-language zero-float verification suite analyzing **DeepSeek's Manifold-Constrained Hyper-Connections (mHC)** (`arXiv:2512.24880v2`: expansion rate $n = 4$, Sinkhorn–Knopp iteration $M^{(t)} = \mathcal{T}_r(\mathcal{T}_c(M^{(t-1)}))$ with $t_{\max} = 20$ over $L = 60$ sublayers).

---

## Key Results

### 1. Pure-Kernel Lean 4.37.0 Theorems (`271` Audited Public Theorems)
All proofs hold over an **arbitrary linearly ordered field** `OrderedField K` (inhabited non-vacuously by `QField : OrderedField QRat`), with **zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms**.

| Module | Public Theorems | Role | Core Certified Results |
|---|---:|---|---|
| `MHCCert/BirkhoffNorms.lean` | 51 | Domain | Heterogeneous closure of $\mathcal{B}_n$ under $M_1 \cdots M_L$, Schur test $\|Mx\|_2^2 \le RC\|x\|_2^2$, heterogeneous ceiling $\|M_1 \cdots M_L\|_1 \le n$, `BvN-24` inclusion & heterogeneous $\ell_2$-nonexpansiveness |
| `MHCCert/SinkhornExact.lean` | 62 | Domain | Pure-algebraic Birkhoff–Bushell contraction, certified $(\kappa, t) = (4, 20)$ & $(8, 20)$, exact $O(1/t)$ Star closed form ($28/27$, $> 2.576$), universally sound $2^{64}$-dyadic interval checkers |
| `MHCCert/WitnessTables.lean` | 3 | Domain | Strictly positive $t_{\max}=20$ counterexamples $U_4(2^{-16})$, $B_4(2^{-18})$, $B_4(2^{-20})$ |
| `MHCCert/DualNewton.lean` | 11 | Domain | Exact $24$-square PD identity for closed-form $3\times 3$ Hessian `dualHess3`, Sylvester $\det > 0$, exact Cramer solve, strict descent $g^\top \Delta u < 0$ |
| `MHCCert/HardwarePrecision.lean` | 27 | Domain | BF16 single-step Models A (`1031/1024`) & B (`1023/1024`), exact minimal underflow thresholds (FP8 `Δ=7`, BF16 FTZ `Δ=88`, BF16 IEEE `Δ=93`), permanent Sinkhorn trap $> 3$ for all $t \ge 0$ |
| **Domain Subtotal** | **154** | **Domain** | |
| `MHCCert/OrderedField.lean` | 117 | Foundation | Zero-Mathlib `OrderedField K`, exact rational `QRat`, `QField` inhabitant |
| **Total Audited (`Audit.lean`)** | **271** | **Exact Set Match** | `59` zero-axiom theorems, `212` standard axioms (`propext`, `Classical.choice`, `Quot.sound`) |

### 2. Certified Positive-Regime Contraction vs. Near-Boundary Counterexamples ($n = 4, t_{\max} = 20, L = 60$)

- **Heterogeneous Universal Ceiling (`rowStochastic_prod_n_ceiling`, `rowStochastic_prod_l2_n_ceiling`):** Because DeepSeek's Eq. (9) ends with $\mathcal{T}_r$, every iterate $M_\ell^{(t)}$ is row-stochastic, so ANY heterogeneous layer product $M_1 \cdots M_L$ obeys $\|M_1 \cdots M_L\|_1 \le 4$ and $\|(M_1 \cdots M_L) x\|_2^2 \le 4\|x\|_2^2$ unconditionally (ruling out unbounded $3000\times$ HC blowup).
- **Benign Exponential Contraction (`sinkhornIter_birkhoff_bushell_exact`):** Under cross-ratio bound $\kappa^2$, backward gain contracts at rate $\bigl((\kappa-1)/(\kappa+1)\bigr)^{2t-1}$, certifying $\|M^{(20)}\|_1 \le 1.00000001$ ($\kappa = 4$) and $\le 1.0002$ ($\kappa = 8$, corresponding to logit spread $\Delta \le \ln 8 \approx 2.08$).
- **Regime Coverage Note:** Certified contraction instances cover $\Delta \le 2.08$, our 500-step GPT training runs observe intermediate spreads $\Delta \le 4.13$ (Sinkhorn-20, empirical 60-sublayer gain `1.0009`) to $\Delta \le 5.95$ (BvN-24), and our certified near-boundary counterexamples below occur at $\Delta \in [11.09, 13.86]$ ($\approx 2.7\text{--}3.4\times$ the observed training spread; exhaustive $2^{16}$-corner scan bridges $\Delta \in [4, 20]$).
- **Certified Strictly Positive $t_{\max}=20$ Counterexamples (`WitnessTables.lean`):**

| Matrix | Strictly Positive? | Logit Spread $\Delta$ | Certified 1-Layer $\|M^{(20)}\|_1$ | Certified 60-Layer $\|(M^{(20)})^{60}\|_1$ | % of $n=4$ Ceiling |
|---|:---:|---:|---:|---:|---:|
| Star $U_4$ (boundary) | No (zeros) | $\infty$ | $= 28/27 \approx 1.037037$ | $> 2.576$ | $64.4\%$ |
| $U_4(2^{-16})$ | **Yes** | $16\ln 2 \approx 11.09$ | $> 1.034635$ | $> 2.3334$ | $58.3\%$ |
| $B_4(2^{-18})$ | **Yes** | $18\ln 2 \approx 12.48$ | $> 1.072893$ | $> 3.3228$ | $83.1\%$ |
| $B_4(2^{-20})$ | **Yes** | $20\ln 2 \approx 13.86$ | $> 1.076060$ | **$> 3.6952$** | **$92.4\%$** |

### 3. Bit-Exact Hardware Failure Modes (`HardwarePrecision.lean`)

- **Benign BF16 Single-Step Row-Normalization Drift (Kernel-Model Sensitivity):** On symmetric circulant rows `[0x3f81, 0x3f93, 0x3f93, 0x3f93]` (`[129/128, 147/128, ...]`, condition ratio `1.14`, exact sum `4.453125`), a single $\mathcal{T}_r$ pass depends critically on the accumulation model:
  - **Model A (exact/FP32 sum rounded once to BF16 RNE → BF16 div):** sum rounds tie-to-even to `0x408e` (`71/16 = 4.4375`), normalized row `[0x3e69, 0x3e85, 0x3e85, 0x3e85]` sums to **`1031/1024`**, giving **$> 1.5049\times$** over 60 identical layers.
  - **Model B (sequential left-to-right BF16 RNE accumulation → BF16 div):** partial sums `0x400a → 0x4054 → 0x408f` (`143/32 = 4.46875`), normalized row `[0x3e67, 0x3e84, 0x3e84, 0x3e84]` sums to **`1023/1024`**, contracting to **`< 0.9431×`** over 60 identical layers.
  - **Model C (FP32 sum kept unrounded, DeepSeek reference):** exact `1.0000×` (zero drift).
- **Exact Minimal Underflow Thresholds & Permanent Sinkhorn Trap:** Under the threat model where $M^{(0)} = \exp(\widetilde{H} - \max \widetilde{H})$ is stored in low precision prior to Sinkhorn normalization, Lean certifies both sufficiency and exact integer minimality:
  - **FP8 E4M3FN** (`min_pos = 2^-9`, RNE flush `< 2^-10`): exact minimal integer **`Δ = 7`** (`Δ = 6` survives).
  - **BF16 FTZ** (`min_normal = 2^-126`): exact minimal integer **`Δ = 88`** (`Δ = 87` survives).
  - **BF16 IEEE gradual subnormals** (`min_subnormal = 2^-133`, RNE flush `< 2^-134`): exact minimal integer **`Δ = 93`** (`Δ = 92` survives; e.g. $e^{-89}$ is a representable BF16 subnormal).
  - Once the 9 off-support entries flush to exact `0`, an algebraic invariant permanently traps $\|M^{(t)}\|_1 > 3$ for **all** $t \ge 0$ (whereas FP64 converges to `1.0`).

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
- `BvN-24` is a **reparametrization** over 24 permutation logits (not a projection of $\widetilde{H}$); Lean proves inclusion $\operatorname{Im}(M_{\mathrm{BvN}}) \subseteq \mathcal{B}_4$ and heterogeneous $\ell_2$-nonexpansiveness, while surjectivity is Birkhoff's classical theorem (external to Lean). On 3-seed FineWeb-10B GPT training, `BvN-24` achieves lower validation loss than `Sinkhorn-20` on **all 3/3 seeds** (`5.9403` vs `6.0114`, `5.9560` vs `5.9859`, `5.9413` vs `5.9758`; paired differences `0.0711, 0.0299, 0.0345`; mean `-0.0452 ± 0.0226`, **paired `t = 3.47`, `df = 2`, two-sided `p = 0.074`** — suggestive at `n = 3` seeds rather than `p < 0.05`) with half the seed std (`0.0088` vs `0.0183`) and `1,160×` tighter Birkhoff defect; it adds `+0.99%` parameters (`+737,760` from 24 vs 16 mixing logits) and targets $n = 4$ / small $n$ ($n!$).
- `Hybrid-CN6+1` is a drop-in $16$-logit solver matching `Sinkhorn-20` loss and throughput (within `0.9%`) with `820×` tighter Birkhoff defect in training; Lean certifies positive-definiteness and strict descent of the closed-form $3\times 3$ step (`DualNewton.lean`) without formalizing real derivatives or global convergence (consistent with the `0.171` tail max defect on extreme $U[-8,8]$ samples at 6 steps).
- Unconstrained `HC` achieves the lowest $500$-step validation loss (`5.8131`) while exhibiting `644×` / `1,662×` / `4,460×` $60$-sublayer backward gain explosion across the 3 seeds; $1$-stream `ResNet` (`5.9367`) remains within $1\sigma$ of `BvN-24` at this $16.38\text{M}$-token short horizon.

---

## Independent Verification & Reproduction

```bash
# 1. Lean 4.37.0 clean build & 271/271 axiom audit
cd lean && lake build MHCCert && lake env lean MHCCert/Audit.lean && cd ..

# 2. Verify SHA-256 data integrity
(cd data && shasum -a 256 -c SHA256SUMS.txt)

# 3. Independent zero-float rational verifiers (Python AST, strict ISO C99, Julia)
python3 verifiers/python/verify_mhc_certs.py --ast-zero-float
cc -std=c99 -Wall -Wextra -Wpedantic -pedantic-errors -Werror -O2 \
  -o /tmp/verify_mhc_certs verifiers/c99/verify_mhc_certs.c
/tmp/verify_mhc_certs data/mhc_certificates.json
julia verifiers/julia/verify_mhc_certs.jl

# 4. 16-case negative tamper falsifiability suite (Python + ISO C99)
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
│       ├── BirkhoffNorms.lean       # 51 theorems (heterogeneous closure, Schur l2, ceiling, BvN-24)
│       ├── SinkhornExact.lean       # 62 theorems (Birkhoff-Bushell, U_n, dyadic soundness)
│       ├── WitnessTables.lean       # 3 certified strictly positive t=20 witnesses
│       ├── DualNewton.lean          # 11 theorems (24-square PD Hessian, Cramer descent)
│       ├── HardwarePrecision.lean   # 27 theorems (BF16 Models A/B, minimal FP8/BF16 traps)
│       └── Audit.lean               # #print axioms on all 271 public theorems
├── data/
│   ├── mhc_certificates.json         # Zero-float exact rational certificate manifest
│   ├── mhc_cpu_empirical.json        # Reproducible CPU benchmark results
│   ├── mhc_gpu_blackwell_results.json # 3-seed RTX PRO 6000 Blackwell GPU results
│   └── SHA256SUMS.txt                # SHA-256 checksums
├── verifiers/
│   ├── python/verify_mhc_certs.py    # Zero-float Python verifier (--ast-zero-float)
│   ├── python/test_negative_tamper.py # 16/16 tamper rejection suite (Python + C99)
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
