import MHCCert.SinkhornExact

/-!
# Bit-Exact IEEE-754 `bfloat16` & `FP8 E4M3FN` Hardware Counterexamples for DeepSeek `mHC`

100% pure-kernel Lean 4.37.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Proves unconditionally over ANY `OrderedField K`:
1. Exact IEEE-754 `bfloat16` decoder `bf16PosValQ` (normals `≥ 2^{-126}` and subnormals down to `2^{-133}`)
   and `FP8 E4M3FN` decoder `fp8E4M3FNPosValQ` (subnormals down to `2^{-9}`).
2. **Benign `bfloat16` Row-Normalization Drift, Non-Associativity & Symmetry Breaking:**
   On the benign symmetric circulant `bfloat16` matrix with diagonal `0x3f81` (`129/128`) and off-diagonal
   `0x3f93` (`147/128`, condition ratio `147/129 ≈ 1.14`), for a single `T_r` normalization step:
   - *Model A (exact/FP32 row sum rounded once to BF16 RNE → BF16 division):* every row sums to `0x408e = 71/16`,
     normalized row sum is `1031 / 1024 > 1`, yielding `(1031/1024)^60 > 15049/10000` over 60 identical layers.
   - *Model B1 (diagonal-first sequential BF16 accumulation → BF16 division):* sum rounds to `0x408f = 143/32`,
     normalized row sum is `1023 / 1024 < 1`, yielding `(1023/1024)^60 < 9431/10000` (contraction).
   - *Model B2 (fixed left-to-right column-order sequential BF16 accumulation on the circulant matrix):*
     floating-point non-associativity produces `0x408f` (row sum `1023/1024`) on rows `0, 1, 2` but
     `0x4013 -> 0x405c -> 0x408e` (row sum `1031/1024`) on row `3`, breaking circulant symmetry and
     reversing contraction into net amplification on `matPow bf16SeqMat4 60`:
     `‖M^60‖_∞ ∈ (1.066327, 1.066328)` and `‖M^60‖_1 ∈ (1.060314, 1.060315)`.
3. **Exact Minimal Integer Underflow Thresholds (`FP8 E4M3FN`, `BF16 FTZ`, `BF16 IEEE Subnormals`):**
   Using the certified Taylor bracket `1359/500 < ∑_{k=0}^7 1/k! < e < ∑_{k=0}^7 1/k! + 1/(7·7!) < 2719/1000`:
   - `FP8 E4M3FN` (min positive `0x01 = 2^{-9}`, RNE zero-flush `< 2^{-10}`): exact minimal integer `Δ = 7`
     (`fp8_e4m3fn_delta7_underflow` & `fp8_e4m3fn_delta6_survives`).
   - `bfloat16` under flush-to-zero (normal min `0x0080 = 2^{-126}`): exact minimal integer `Δ = 88`
     (`bf16_delta88_ftz_underflow` & `bf16_delta87_ftz_survives`).
   - `bfloat16` with IEEE gradual underflow (subnormal min `0x0001 = 2^{-133}`, RNE flush `< 2^{-134}`):
     exact minimal integer `Δ = 93` (`bf16_delta93_ieee_underflow` & `bf16_delta92_ieee_survives`).
4. **Permanent Non-Birkhoff Fixed-Point Trap (`underflow_sinkhorn_permanent_trap`):**
   When the exponentiated kernel `M^{(0)} = exp(H̃ - max H̃)` is stored in low precision and its 9
   off-support entries flush to exact `0`, `trapMat4` satisfies `3 < colSum (sinkhornIter trapMat4 t) 0`
   for EVERY `t ≥ 0`, permanently destroying Birkhoff convergence.
-/

namespace MHCCert

/-! ## Section 1: Exact IEEE-754 `bfloat16` & `FP8 E4M3FN` Bit-Level Rational Decoders -/

/-- Exact positive rational value of a non-negative `bfloat16` 16-bit word
    (bit 15 = 0, exponent `e ∈ 0..254`, 7-bit mantissa `m ∈ 0..127`). -/
def bf16PosValQ (code : Nat) : QRat :=
  let e := (code / 128) % 256
  let m := code % 128
  if e == 0 then
    QRat.mkNorm (m : Int) (pow2Nat 133) (pow2Nat_pos 133)
  else if e ≥ 134 then
    let num : Int := ((128 + m) * pow2Nat (e - 134) : Nat)
    QRat.mkNorm num 1 (by omega)
  else
    let shift := 134 - e
    QRat.mkNorm ((128 + m : Nat) : Int) (pow2Nat shift) (pow2Nat_pos shift)

/-- Exact positive rational value of an `FP8 E4M3FN` 8-bit unsigned code (`0..126`, `127 = NaN`). -/
def fp8E4M3FNPosValQ (code : Nat) : QRat :=
  let e := (code / 8) % 16
  let m := code % 8
  if e == 0 then
    QRat.mkNorm (m : Int) 512 (by omega)
  else if e ≥ 10 then
    let num : Int := ((8 + m) * pow2Nat (e - 10) : Nat)
    QRat.mkNorm num 1 (by omega)
  else
    let shift := 10 - e
    QRat.mkNorm ((8 + m : Nat) : Int) (pow2Nat shift) (pow2Nat_pos shift)

/-- Exact positive `bfloat16` RNE predicate over any `OrderedField K`:
    code `c` is the exact IEEE-754 round-to-nearest-even encoding of `x` within normal codes
    `1 ≤ c < 0x7f7f` if `x` lies strictly closer to `bf16PosValQ c` than to `c - 1` and `c + 1`
    (or on the exact midpoint with even `c`). -/
def IsBF16PosRNE {K : Type u} [OrderedField K] (x : K) (c : Nat) : Prop :=
  let v := (bf16PosValQ c).toField K
  let vlo := (bf16PosValQ (c - 1)).toField K
  let vhi := (bf16PosValQ (c + 1)).toField K
  if c % 2 == 0 then
    vlo + v ≤ (1 + 1) * x ∧ (1 + 1) * x ≤ v + vhi
  else
    vlo + v < (1 + 1) * x ∧ (1 + 1) * x < v + vhi

/-! ## Section 2: Benign Symmetric `bfloat16` Row-Normalization Drift (`1031 / 1024`) -/

section BF16Drift

variable {K : Type u} [OrderedField K]

theorem bf16_0x3f81_val : (bf16PosValQ 0x3f81).toField K = ofNat K 129 / ofNat K 128 := by
  have h : QRat.eqB (bf16PosValQ 0x3f81) (QRat.mkNorm (129 : Nat) 128 (by omega)) = true := by decide
  rw [QRat.eqB_sound (K := K) h, qmk_toField]

theorem bf16_0x3f93_val : (bf16PosValQ 0x3f93).toField K = ofNat K 147 / ofNat K 128 := by
  have h : QRat.eqB (bf16PosValQ 0x3f93) (QRat.mkNorm (147 : Nat) 128 (by omega)) = true := by decide
  rw [QRat.eqB_sound (K := K) h, qmk_toField]

theorem bf16_0x408e_val : (bf16PosValQ 0x408e).toField K = ofNat K 71 / ofNat K 16 := by
  have h : QRat.eqB (bf16PosValQ 0x408e) (QRat.mkNorm (71 : Nat) 16 (by omega)) = true := by decide
  rw [QRat.eqB_sound (K := K) h, qmk_toField]

theorem bf16_0x3e69_val : (bf16PosValQ 0x3e69).toField K = ofNat K 233 / ofNat K 1024 := by
  have h : QRat.eqB (bf16PosValQ 0x3e69) (QRat.mkNorm (233 : Nat) 1024 (by omega)) = true := by decide
  rw [QRat.eqB_sound (K := K) h, qmk_toField]

theorem bf16_0x3e85_val : (bf16PosValQ 0x3e85).toField K = ofNat K 133 / ofNat K 512 := by
  have h : QRat.eqB (bf16PosValQ 0x3e85) (QRat.mkNorm (133 : Nat) 512 (by omega)) = true := by decide
  rw [QRat.eqB_sound (K := K) h, qmk_toField]

/-- Exact `bfloat16` RNE sum of `[0x3f81, 0x3f93, 0x3f93, 0x3f93]` is `0x408e = 71/16`. -/
theorem bf16_witness_sum_rne :
    let a := (bf16PosValQ 0x3f81).toField K
    let b := (bf16PosValQ 0x3f93).toField K
    IsBF16PosRNE (a + b + b + b) 0x408e := by
  dsimp only [IsBF16PosRNE]
  have heven : (0x408e % 2 == 0) = true := by decide
  simp only [heven, ↓reduceIte]
  let qA := bf16PosValQ 0x3f81
  let qB := bf16PosValQ 0x3f93
  let qSum : QRat := qA + qB + qB + qB
  let qTwo : QRat := QRat.mkNorm (2 : Nat) 1 (by omega)
  have hlo : QRat.leB (bf16PosValQ 0x408d + bf16PosValQ 0x408e) (qTwo * qSum) = true := by decide
  have hhi : QRat.leB (qTwo * qSum) (bf16PosValQ 0x408e + bf16PosValQ 0x408f) = true := by decide
  have hloK := QRat.leB_sound (K := K) hlo
  have hhiK := QRat.leB_sound (K := K) hhi
  have hq2 : qTwo.toField K = (1 + 1 : K) := by
    dsimp only [qTwo]; rw [qmk_toField, ofNat_one, div_one]
    change (0 : K) + 1 + 1 = 1 + 1; rw [OrderedField.zero_add]
  simp only [qSum, QRat.toField_add, QRat.toField_mul, hq2] at hloK hhiK
  exact ⟨hloK, hhiK⟩

/-- Exact `bfloat16` RNE quotients `0x3f81 / 0x408e -> 0x3e69` and `0x3f93 / 0x408e -> 0x3e85`. -/
theorem bf16_witness_quotients_rne :
    IsBF16PosRNE ((bf16PosValQ 0x3f81).toField K / (bf16PosValQ 0x408e).toField K) 0x3e69 ∧
    IsBF16PosRNE ((bf16PosValQ 0x3f93).toField K / (bf16PosValQ 0x408e).toField K) 0x3e85 := by
  let qA := bf16PosValQ 0x3f81
  let qB := bf16PosValQ 0x3f93
  let qS := bf16PosValQ 0x408e
  let qTwo : QRat := QRat.mkNorm (2 : Nat) 1 (by omega)
  have hS_ne : qS.num ≠ 0 := by decide
  have hq2 : qTwo.toField K = (1 + 1 : K) := by
    dsimp only [qTwo]; rw [qmk_toField, ofNat_one, div_one]
    change (0 : K) + 1 + 1 = 1 + 1; rw [OrderedField.zero_add]
  constructor
  · dsimp only [IsBF16PosRNE]
    have hodd : (0x3e69 % 2 == 0) = false := by decide
    simp only [hodd, Bool.false_eq_true, ↓reduceIte]
    have hlo : QRat.ltB (bf16PosValQ 0x3e68 + bf16PosValQ 0x3e69) (qTwo * QRat.div qA qS) = true := by decide
    have hhi : QRat.ltB (qTwo * QRat.div qA qS) (bf16PosValQ 0x3e69 + bf16PosValQ 0x3e6a) = true := by decide
    have hloK := QRat.ltB_sound (K := K) hlo
    have hhiK := QRat.ltB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, QRat.toField_div _ _ hS_ne, hq2] at hloK hhiK
    exact ⟨hloK, hhiK⟩
  · dsimp only [IsBF16PosRNE]
    have hodd : (0x3e85 % 2 == 0) = false := by decide
    simp only [hodd, Bool.false_eq_true, ↓reduceIte]
    have hlo : QRat.ltB (bf16PosValQ 0x3e84 + bf16PosValQ 0x3e85) (qTwo * QRat.div qB qS) = true := by decide
    have hhi : QRat.ltB (qTwo * QRat.div qB qS) (bf16PosValQ 0x3e85 + bf16PosValQ 0x3e86) = true := by decide
    have hloK := QRat.ltB_sound (K := K) hlo
    have hhiK := QRat.ltB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, QRat.toField_div _ _ hS_ne, hq2] at hloK hhiK
    exact ⟨hloK, hhiK⟩

/-- **Benign `bfloat16` Row-Normalization Drift Theorem:**
    The exact sum of the `bfloat16`-normalized row `[0x3e69, 0x3e85, 0x3e85, 0x3e85]` equals
    `1031 / 1024 > 1`, and over `L = 60` layers `(1031 / 1024)^60 > 15049 / 10000 > 3/2`. -/
theorem bf16_benign_row_norm_sum_eq :
    (bf16PosValQ 0x3e69).toField K + (bf16PosValQ 0x3e85).toField K +
      (bf16PosValQ 0x3e85).toField K + (bf16PosValQ 0x3e85).toField K =
      ofNat K 1031 / ofNat K 1024 := by
  let qRa := bf16PosValQ 0x3e69
  let qRb := bf16PosValQ 0x3e85
  let qSum : QRat := qRa + qRb + qRb + qRb
  have h : QRat.eqB qSum (QRat.mkNorm (1031 : Nat) 1024 (by omega)) = true := by decide
  have heq := QRat.eqB_sound (K := K) h
  simp only [qSum, QRat.toField_add, qmk_toField] at heq
  exact heq

theorem bf16_benign_60layer_amplification :
    ofNat K 15049 / ofNat K 10000 < powK (ofNat K 1031 / ofNat K 1024) 60 := by
  rw [powK_div (ofNat_ne_zero (by omega)), powK_ofNat, powK_ofNat]
  have h10000 : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have hden : (0 : K) < ofNat K (Nat.pow 1024 60) := ofNat_pos (Nat.pow_pos (by omega))
  apply (div_lt_iff_pos h10000).mpr
  rw [OrderedField.mul_comm, mul_div_assoc _ _ (ne_of_gt hden)]
  apply (lt_div_iff_pos hden).mpr
  rw [← ofNat_mul, ← ofNat_mul]
  have hnat : 15049 * Nat.pow 1024 60 < 10000 * Nat.pow 1031 60 := by decide
  exact ofNat_lt_of_lt hnat

/-- **Contrast Model B (Sequential Left-to-Right BF16 Accumulation):**
    Accumulating `[0x3f81, 0x3f93, 0x3f93, 0x3f93]` step-by-step in BF16 RNE yields
    `0x400a -> 0x4054 -> 0x408f` (`143/32 = 4.46875`). -/
theorem bf16_seq_sum_rne :
    IsBF16PosRNE ((bf16PosValQ 0x3f81).toField K + (bf16PosValQ 0x3f93).toField K) 0x400a ∧
    IsBF16PosRNE ((bf16PosValQ 0x400a).toField K + (bf16PosValQ 0x3f93).toField K) 0x4054 ∧
    IsBF16PosRNE ((bf16PosValQ 0x4054).toField K + (bf16PosValQ 0x3f93).toField K) 0x408f := by
  let qTwo : QRat := QRat.mkNorm (2 : Nat) 1 (by omega)
  have hq2 : qTwo.toField K = (1 + 1 : K) := by
    dsimp only [qTwo]; rw [qmk_toField, ofNat_one, div_one]
    change (0 : K) + 1 + 1 = 1 + 1; rw [OrderedField.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [IsBF16PosRNE]
    have hev : (0x400a % 2 == 0) = true := by decide
    simp only [hev, ↓reduceIte]
    have hlo : QRat.leB (bf16PosValQ 0x4009 + bf16PosValQ 0x400a) (qTwo * (bf16PosValQ 0x3f81 + bf16PosValQ 0x3f93)) = true := by decide
    have hhi : QRat.leB (qTwo * (bf16PosValQ 0x3f81 + bf16PosValQ 0x3f93)) (bf16PosValQ 0x400a + bf16PosValQ 0x400b) = true := by decide
    have hloK := QRat.leB_sound (K := K) hlo; have hhiK := QRat.leB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, hq2] at hloK hhiK; exact ⟨hloK, hhiK⟩
  · dsimp only [IsBF16PosRNE]
    have hev : (0x4054 % 2 == 0) = true := by decide
    simp only [hev, ↓reduceIte]
    have hlo : QRat.leB (bf16PosValQ 0x4053 + bf16PosValQ 0x4054) (qTwo * (bf16PosValQ 0x400a + bf16PosValQ 0x3f93)) = true := by decide
    have hhi : QRat.leB (qTwo * (bf16PosValQ 0x400a + bf16PosValQ 0x3f93)) (bf16PosValQ 0x4054 + bf16PosValQ 0x4055) = true := by decide
    have hloK := QRat.leB_sound (K := K) hlo; have hhiK := QRat.leB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, hq2] at hloK hhiK; exact ⟨hloK, hhiK⟩
  · dsimp only [IsBF16PosRNE]
    have hod : (0x408f % 2 == 0) = false := by decide
    simp only [hod, Bool.false_eq_true, ↓reduceIte]
    have hlo : QRat.ltB (bf16PosValQ 0x408e + bf16PosValQ 0x408f) (qTwo * (bf16PosValQ 0x4054 + bf16PosValQ 0x3f93)) = true := by decide
    have hhi : QRat.ltB (qTwo * (bf16PosValQ 0x4054 + bf16PosValQ 0x3f93)) (bf16PosValQ 0x408f + bf16PosValQ 0x4090) = true := by decide
    have hloK := QRat.ltB_sound (K := K) hlo; have hhiK := QRat.ltB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, hq2] at hloK hhiK; exact ⟨hloK, hhiK⟩

/-- Under sequential BF16 accumulation (`sum = 0x408f`), quotients round to `0x3e67` and `0x3e84`. -/
theorem bf16_seq_quotients_rne :
    IsBF16PosRNE ((bf16PosValQ 0x3f81).toField K / (bf16PosValQ 0x408f).toField K) 0x3e67 ∧
    IsBF16PosRNE ((bf16PosValQ 0x3f93).toField K / (bf16PosValQ 0x408f).toField K) 0x3e84 := by
  let qA := bf16PosValQ 0x3f81
  let qB := bf16PosValQ 0x3f93
  let qS := bf16PosValQ 0x408f
  let qTwo : QRat := QRat.mkNorm (2 : Nat) 1 (by omega)
  have hS_ne : qS.num ≠ 0 := by decide
  have hq2 : qTwo.toField K = (1 + 1 : K) := by
    dsimp only [qTwo]; rw [qmk_toField, ofNat_one, div_one]
    change (0 : K) + 1 + 1 = 1 + 1; rw [OrderedField.zero_add]
  constructor
  · dsimp only [IsBF16PosRNE]
    have hodd : (0x3e67 % 2 == 0) = false := by decide
    simp only [hodd, Bool.false_eq_true, ↓reduceIte]
    have hlo : QRat.ltB (bf16PosValQ 0x3e66 + bf16PosValQ 0x3e67) (qTwo * QRat.div qA qS) = true := by decide
    have hhi : QRat.ltB (qTwo * QRat.div qA qS) (bf16PosValQ 0x3e67 + bf16PosValQ 0x3e68) = true := by decide
    have hloK := QRat.ltB_sound (K := K) hlo; have hhiK := QRat.ltB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, QRat.toField_div _ _ hS_ne, hq2] at hloK hhiK
    exact ⟨hloK, hhiK⟩
  · dsimp only [IsBF16PosRNE]
    have hev : (0x3e84 % 2 == 0) = true := by decide
    simp only [hev, ↓reduceIte]
    have hlo : QRat.leB (bf16PosValQ 0x3e83 + bf16PosValQ 0x3e84) (qTwo * QRat.div qB qS) = true := by decide
    have hhi : QRat.leB (qTwo * QRat.div qB qS) (bf16PosValQ 0x3e84 + bf16PosValQ 0x3e85) = true := by decide
    have hloK := QRat.leB_sound (K := K) hlo; have hhiK := QRat.leB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, QRat.toField_div _ _ hS_ne, hq2] at hloK hhiK
    exact ⟨hloK, hhiK⟩

/-- Under sequential BF16 accumulation, the normalized row sum equals `1023/1024 < 1`
    and contracts below `9431/10000` (`0.9431×`) over 60 identical layers. -/
theorem bf16_seq_row_norm_sum_eq :
    (bf16PosValQ 0x3e67).toField K + (bf16PosValQ 0x3e84).toField K +
      (bf16PosValQ 0x3e84).toField K + (bf16PosValQ 0x3e84).toField K =
      ofNat K 1023 / ofNat K 1024 := by
  let qSum : QRat := bf16PosValQ 0x3e67 + bf16PosValQ 0x3e84 + bf16PosValQ 0x3e84 + bf16PosValQ 0x3e84
  have h : QRat.eqB qSum (QRat.mkNorm (1023 : Nat) 1024 (by omega)) = true := by decide
  have heq := QRat.eqB_sound (K := K) h
  simp only [qSum, QRat.toField_add, qmk_toField] at heq
  exact heq

theorem bf16_seq_60layer_contraction :
    powK (ofNat K 1023 / ofNat K 1024) 60 < ofNat K 9431 / ofNat K 10000 := by
  rw [powK_div (ofNat_ne_zero (by omega)), powK_ofNat, powK_ofNat]
  have h10000 : (0 : K) < ofNat K 10000 := ofNat_pos (by omega)
  have hden : (0 : K) < ofNat K (Nat.pow 1024 60) := ofNat_pos (Nat.pow_pos (by omega))
  apply (div_lt_iff_pos hden).mpr
  rw [OrderedField.mul_comm, mul_div_assoc _ _ (ne_of_gt h10000)]
  apply (lt_div_iff_pos h10000).mpr
  rw [← ofNat_mul, ← ofNat_mul]
  have hnat : Nat.pow 1023 60 * 10000 < Nat.pow 1024 60 * 9431 := by decide
  exact ofNat_lt_of_lt hnat

/-- **Model B2 — Row 2 Fixed Column-Order Sequential BF16 Accumulation (`[b, b, a, b]`):**
    `0x3f93 + 0x3f93 -> 0x4013`, `+ 0x3f81 -> 0x4054`, `+ 0x3f93 -> 0x408f` (`143/32`). -/
theorem bf16_seq_row2_sum_rne :
    IsBF16PosRNE ((bf16PosValQ 0x3f93).toField K + (bf16PosValQ 0x3f93).toField K) 0x4013 ∧
    IsBF16PosRNE ((bf16PosValQ 0x4013).toField K + (bf16PosValQ 0x3f81).toField K) 0x4054 ∧
    IsBF16PosRNE ((bf16PosValQ 0x4054).toField K + (bf16PosValQ 0x3f93).toField K) 0x408f := by
  let qTwo : QRat := QRat.mkNorm (2 : Nat) 1 (by omega)
  have hq2 : qTwo.toField K = (1 + 1 : K) := by
    dsimp only [qTwo]; rw [qmk_toField, ofNat_one, div_one]
    change (0 : K) + 1 + 1 = 1 + 1; rw [OrderedField.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [IsBF16PosRNE]
    have hod : (0x4013 % 2 == 0) = false := by decide
    simp only [hod, Bool.false_eq_true, ↓reduceIte]
    have hlo : QRat.ltB (bf16PosValQ 0x4012 + bf16PosValQ 0x4013) (qTwo * (bf16PosValQ 0x3f93 + bf16PosValQ 0x3f93)) = true := by decide
    have hhi : QRat.ltB (qTwo * (bf16PosValQ 0x3f93 + bf16PosValQ 0x3f93)) (bf16PosValQ 0x4013 + bf16PosValQ 0x4014) = true := by decide
    have hloK := QRat.ltB_sound (K := K) hlo; have hhiK := QRat.ltB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, hq2] at hloK hhiK; exact ⟨hloK, hhiK⟩
  · dsimp only [IsBF16PosRNE]
    have hev : (0x4054 % 2 == 0) = true := by decide
    simp only [hev, ↓reduceIte]
    have hlo : QRat.leB (bf16PosValQ 0x4053 + bf16PosValQ 0x4054) (qTwo * (bf16PosValQ 0x4013 + bf16PosValQ 0x3f81)) = true := by decide
    have hhi : QRat.leB (qTwo * (bf16PosValQ 0x4013 + bf16PosValQ 0x3f81)) (bf16PosValQ 0x4054 + bf16PosValQ 0x4055) = true := by decide
    have hloK := QRat.leB_sound (K := K) hlo; have hhiK := QRat.leB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, hq2] at hloK hhiK; exact ⟨hloK, hhiK⟩
  · dsimp only [IsBF16PosRNE]
    have hod : (0x408f % 2 == 0) = false := by decide
    simp only [hod, Bool.false_eq_true, ↓reduceIte]
    have hlo : QRat.ltB (bf16PosValQ 0x408e + bf16PosValQ 0x408f) (qTwo * (bf16PosValQ 0x4054 + bf16PosValQ 0x3f93)) = true := by decide
    have hhi : QRat.ltB (qTwo * (bf16PosValQ 0x4054 + bf16PosValQ 0x3f93)) (bf16PosValQ 0x408f + bf16PosValQ 0x4090) = true := by decide
    have hloK := QRat.ltB_sound (K := K) hlo; have hhiK := QRat.ltB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, hq2] at hloK hhiK; exact ⟨hloK, hhiK⟩

/-- **Model B2 — Row 3 Fixed Column-Order Sequential BF16 Accumulation (`[b, b, b, a]`):**
    Non-associativity rounds `b + b + b = 441/128` tie-to-even to `0x405c` (`55/16`),
    then `+ a = 569/128` to `0x408e` (`71/16`), producing row sum `1031/1024` instead of `1023/1024`! -/
theorem bf16_seq_row3_sum_rne :
    IsBF16PosRNE ((bf16PosValQ 0x3f93).toField K + (bf16PosValQ 0x3f93).toField K) 0x4013 ∧
    IsBF16PosRNE ((bf16PosValQ 0x4013).toField K + (bf16PosValQ 0x3f93).toField K) 0x405c ∧
    IsBF16PosRNE ((bf16PosValQ 0x405c).toField K + (bf16PosValQ 0x3f81).toField K) 0x408e := by
  let qTwo : QRat := QRat.mkNorm (2 : Nat) 1 (by omega)
  have hq2 : qTwo.toField K = (1 + 1 : K) := by
    dsimp only [qTwo]; rw [qmk_toField, ofNat_one, div_one]
    change (0 : K) + 1 + 1 = 1 + 1; rw [OrderedField.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · exact bf16_seq_row2_sum_rne.1
  · dsimp only [IsBF16PosRNE]
    have hev : (0x405c % 2 == 0) = true := by decide
    simp only [hev, ↓reduceIte]
    have hlo : QRat.leB (bf16PosValQ 0x405b + bf16PosValQ 0x405c) (qTwo * (bf16PosValQ 0x4013 + bf16PosValQ 0x3f93)) = true := by decide
    have hhi : QRat.leB (qTwo * (bf16PosValQ 0x4013 + bf16PosValQ 0x3f93)) (bf16PosValQ 0x405c + bf16PosValQ 0x405d) = true := by decide
    have hloK := QRat.leB_sound (K := K) hlo; have hhiK := QRat.leB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, hq2] at hloK hhiK; exact ⟨hloK, hhiK⟩
  · dsimp only [IsBF16PosRNE]
    have hev : (0x408e % 2 == 0) = true := by decide
    simp only [hev, ↓reduceIte]
    have hlo : QRat.leB (bf16PosValQ 0x408d + bf16PosValQ 0x408e) (qTwo * (bf16PosValQ 0x405c + bf16PosValQ 0x3f81)) = true := by decide
    have hhi : QRat.leB (qTwo * (bf16PosValQ 0x405c + bf16PosValQ 0x3f81)) (bf16PosValQ 0x408e + bf16PosValQ 0x408f) = true := by decide
    have hloK := QRat.leB_sound (K := K) hlo; have hhiK := QRat.leB_sound (K := K) hhi
    simp only [QRat.toField_add, QRat.toField_mul, hq2] at hloK hhiK; exact ⟨hloK, hhiK⟩

/-- Exact `4 × 4` symmetry-broken normalized matrix produced by Model B2 (fixed column-order
    left-to-right sequential BF16 RNE row normalization of the symmetric circulant matrix):
    rows `0, 1, 2` have `[231, 264, 264, 264]/1024` (and permutations); row `3` has `[266, 266, 266, 233]/1024`. -/
def bf16SeqMat4 : Mat K 4 :=
  fun i j =>
    if i.val < 3 then
      (if i = j then ofNat K 231 else ofNat K 264) / ofNat K 1024
    else
      (if j.val < 3 then ofNat K 266 else ofNat K 233) / ofNat K 1024

/-- Exact integer forward row-sum recurrence for `(bf16SeqMat4)^L` scaled by `1024^L`. -/
def bf16SeqFwdRec : Nat → Nat × Nat
  | 0 => (1, 1)
  | n + 1 => let (a, b) := bf16SeqFwdRec n; (759 * a + 264 * b, 798 * a + 233 * b)

/-- Exact integer backward column-sum recurrence for `(bf16SeqMat4)^L` scaled by `1024^L`. -/
def bf16SeqBwdRec : Nat → Nat × Nat
  | 0 => (1, 1)
  | n + 1 => let (a, b) := bf16SeqBwdRec n; (759 * a + 266 * b, 792 * a + 233 * b)

private theorem matPow_succ_left_hw {n : Nat} (M : Mat K n) (L : Nat) :
    matPow M (L + 1) = matMul M (matPow M L) := by
  have h := matPow_add M 1 L
  have h1 : matPow M 1 = M := by
    change matMul (matId n) M = M
    funext i j; unfold matMul matId
    have hc : sumN n (fun k => (if i = k then (1 : K) else 0) * M k j) =
        sumN n (fun k => if k = i then M i j else 0) := by
      apply sumN_congr; intro k
      by_cases hk : k = i
      · subst hk; simp [OrderedField.one_mul]
      · have hk' : i ≠ k := fun he => hk he.symm
        simp [hk, hk', zero_mul]
    rw [hc, sumN_single]
  rw [h1] at h
  have hadd : 1 + L = L + 1 := Nat.add_comm 1 L
  rw [hadd] at h
  exact h

/-- End-to-end exact closed form for all 4 row sums of `matPow bf16SeqMat4 L` over any `OrderedField K`. -/
theorem bf16SeqMat4_pow_rowSum (L : Nat) :
    (∀ i : Fin 4, i.val < 3 → rowSum (matPow (bf16SeqMat4 (K := K)) L) i =
      ofNat K (bf16SeqFwdRec L).1 / ofNat K (Nat.pow 1024 L)) ∧
    rowSum (matPow (bf16SeqMat4 (K := K)) L) ⟨3, by omega⟩ =
      ofNat K (bf16SeqFwdRec L).2 / ofNat K (Nat.pow 1024 L) := by
  induction L with
  | zero =>
    constructor
    · intro i _; change rowSum (matId (K := K) 4) i = ofNat K 1 / ofNat K 1
      rw [(matId_doubly_stochastic 4).1.2 i, ofNat_one, div_one]
    · change rowSum (matId (K := K) 4) ⟨3, by omega⟩ = ofNat K 1 / ofNat K 1
      rw [(matId_doubly_stochastic 4).1.2 ⟨3, by omega⟩, ofNat_one, div_one]
  | succ k ih =>
    have h1024_ne : ofNat K 1024 ≠ (0 : K) := ofNat_ne_zero (by omega)
    have hpow_ne : ofNat K (Nat.pow 1024 k) ≠ (0 : K) := ofNat_ne_zero (Nat.pow_pos (by omega))
    have hpow1_ne : ofNat K (Nat.pow 1024 (k + 1)) ≠ (0 : K) := ofNat_ne_zero (Nat.pow_pos (by omega))
    have hpow_succ : ofNat K (Nat.pow 1024 (k + 1)) = ofNat K 1024 * ofNat K (Nat.pow 1024 k) := by
      have hnp : Nat.pow 1024 (k + 1) = 1024 * Nat.pow 1024 k := by
        change Nat.pow 1024 k * 1024 = 1024 * Nat.pow 1024 k; exact Nat.mul_comm _ _
      rw [hnp, ofNat_mul]
    have hrow0 := ih.1 ⟨0, by omega⟩ (by decide)
    have hrow1 := ih.1 ⟨1, by omega⟩ (by decide)
    have hrow2 := ih.1 ⟨2, by omega⟩ (by decide)
    have hrow3 := ih.2
    have hstep_comb : ∀ c0 c1 c2 c3 : Nat,
        (ofNat K c0 / ofNat K 1024) * (ofNat K (bf16SeqFwdRec k).1 / ofNat K (Nat.pow 1024 k)) +
        (ofNat K c1 / ofNat K 1024) * (ofNat K (bf16SeqFwdRec k).1 / ofNat K (Nat.pow 1024 k)) +
        (ofNat K c2 / ofNat K 1024) * (ofNat K (bf16SeqFwdRec k).1 / ofNat K (Nat.pow 1024 k)) +
        (ofNat K c3 / ofNat K 1024) * (ofNat K (bf16SeqFwdRec k).2 / ofNat K (Nat.pow 1024 k)) =
        ofNat K ((c0 + c1 + c2) * (bf16SeqFwdRec k).1 + c3 * (bf16SeqFwdRec k).2) /
          ofNat K (Nat.pow 1024 (k + 1)) := fun c0 c1 c2 c3 => by
      rw [div_mul_div h1024_ne hpow_ne, div_mul_div h1024_ne hpow_ne,
          div_mul_div h1024_ne hpow_ne, div_mul_div h1024_ne hpow_ne, ← hpow_succ,
          div_add_div_same _ _ hpow1_ne, div_add_div_same _ _ hpow1_ne, div_add_div_same _ _ hpow1_ne]
      congr 1
      rw [ofNat_add, ofNat_mul, ofNat_mul, ofNat_add, ofNat_add, right_distrib, right_distrib]
    constructor
    · intro i hi
      rw [matPow_succ_left_hw, rowSum_matMul, sumN_eq_sum4, hrow0, hrow1, hrow2, hrow3]
      match i with
      | ⟨0, _⟩ =>
        dsimp only [bf16SeqMat4, bf16SeqFwdRec]
        simp only [show (0 : Nat) < 3 by omega, ↓reduceIte, Fin.mk.injEq,
          show ¬ ((0 : Nat) = 1) by omega,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 3) by omega]
        exact hstep_comb 231 264 264 264
      | ⟨1, _⟩ =>
        dsimp only [bf16SeqMat4, bf16SeqFwdRec]
        simp only [show (1 : Nat) < 3 by omega, ↓reduceIte, Fin.mk.injEq,
          show ¬ ((1 : Nat) = 0) by omega,
          show ¬ ((1 : Nat) = 2) by omega, show ¬ ((1 : Nat) = 3) by omega]
        exact hstep_comb 264 231 264 264
      | ⟨2, _⟩ =>
        dsimp only [bf16SeqMat4, bf16SeqFwdRec]
        simp only [show (2 : Nat) < 3 by omega, ↓reduceIte, Fin.mk.injEq,
          show ¬ ((2 : Nat) = 0) by omega, show ¬ ((2 : Nat) = 1) by omega,
          show ¬ ((2 : Nat) = 3) by omega]
        exact hstep_comb 264 264 231 264
      | ⟨3, _⟩ => exact False.elim (by exact (show ¬ (3 < 3) by decide) hi)
    · rw [matPow_succ_left_hw, rowSum_matMul, sumN_eq_sum4, hrow0, hrow1, hrow2, hrow3]
      dsimp only [bf16SeqMat4, bf16SeqFwdRec]
      simp only [show ¬ ((3 : Nat) < 3) by omega, show (0 : Nat) < 3 by omega,
        show (1 : Nat) < 3 by omega, show (2 : Nat) < 3 by omega, ↓reduceIte]
      exact hstep_comb 266 266 266 233

/-- End-to-end exact closed form for all 4 column sums of `matPow bf16SeqMat4 L` over any `OrderedField K`. -/
theorem bf16SeqMat4_pow_colSum (L : Nat) :
    (∀ j : Fin 4, j.val < 3 → colSum (matPow (bf16SeqMat4 (K := K)) L) j =
      ofNat K (bf16SeqBwdRec L).1 / ofNat K (Nat.pow 1024 L)) ∧
    colSum (matPow (bf16SeqMat4 (K := K)) L) ⟨3, by omega⟩ =
      ofNat K (bf16SeqBwdRec L).2 / ofNat K (Nat.pow 1024 L) := by
  induction L with
  | zero =>
    constructor
    · intro j _; change colSum (matId (K := K) 4) j = ofNat K 1 / ofNat K 1
      rw [(matId_doubly_stochastic 4).2.2 j, ofNat_one, div_one]
    · change colSum (matId (K := K) 4) ⟨3, by omega⟩ = ofNat K 1 / ofNat K 1
      rw [(matId_doubly_stochastic 4).2.2 ⟨3, by omega⟩, ofNat_one, div_one]
  | succ k ih =>
    have h1024_ne : ofNat K 1024 ≠ (0 : K) := ofNat_ne_zero (by omega)
    have hpow_ne : ofNat K (Nat.pow 1024 k) ≠ (0 : K) := ofNat_ne_zero (Nat.pow_pos (by omega))
    have hpow1_ne : ofNat K (Nat.pow 1024 (k + 1)) ≠ (0 : K) := ofNat_ne_zero (Nat.pow_pos (by omega))
    have hpow_succ : ofNat K (Nat.pow 1024 (k + 1)) = ofNat K (Nat.pow 1024 k) * ofNat K 1024 := by
      have hnp : Nat.pow 1024 (k + 1) = Nat.pow 1024 k * 1024 := rfl
      rw [hnp, ofNat_mul]
    have hcol0 := ih.1 ⟨0, by omega⟩ (by decide)
    have hcol1 := ih.1 ⟨1, by omega⟩ (by decide)
    have hcol2 := ih.1 ⟨2, by omega⟩ (by decide)
    have hcol3 := ih.2
    have hstep_comb : ∀ c0 c1 c2 c3 : Nat,
        (ofNat K (bf16SeqBwdRec k).1 / ofNat K (Nat.pow 1024 k)) * (ofNat K c0 / ofNat K 1024) +
        (ofNat K (bf16SeqBwdRec k).1 / ofNat K (Nat.pow 1024 k)) * (ofNat K c1 / ofNat K 1024) +
        (ofNat K (bf16SeqBwdRec k).1 / ofNat K (Nat.pow 1024 k)) * (ofNat K c2 / ofNat K 1024) +
        (ofNat K (bf16SeqBwdRec k).2 / ofNat K (Nat.pow 1024 k)) * (ofNat K c3 / ofNat K 1024) =
        ofNat K ((c0 + c1 + c2) * (bf16SeqBwdRec k).1 + c3 * (bf16SeqBwdRec k).2) /
          ofNat K (Nat.pow 1024 (k + 1)) := fun c0 c1 c2 c3 => by
      rw [div_mul_div hpow_ne h1024_ne, div_mul_div hpow_ne h1024_ne,
          div_mul_div hpow_ne h1024_ne, div_mul_div hpow_ne h1024_ne, ← hpow_succ,
          div_add_div_same _ _ hpow1_ne, div_add_div_same _ _ hpow1_ne, div_add_div_same _ _ hpow1_ne]
      congr 1
      rw [ofNat_add, ofNat_mul, ofNat_mul, ofNat_add, ofNat_add, right_distrib, right_distrib,
          OrderedField.mul_comm (ofNat K c0), OrderedField.mul_comm (ofNat K c1),
          OrderedField.mul_comm (ofNat K c2), OrderedField.mul_comm (ofNat K c3)]
    constructor
    · intro j hj
      change colSum (matMul (matPow (bf16SeqMat4 (K := K)) k) bf16SeqMat4) j = _
      rw [colSum_matMul, sumN_eq_sum4, hcol0, hcol1, hcol2, hcol3]
      match j with
      | ⟨0, _⟩ =>
        dsimp only [bf16SeqMat4, bf16SeqBwdRec]
        simp only [show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega,
          show (2 : Nat) < 3 by omega, show ¬ ((3 : Nat) < 3) by omega, ↓reduceIte, Fin.mk.injEq,
          show ¬ ((1 : Nat) = 0) by omega, show ¬ ((2 : Nat) = 0) by omega]
        exact hstep_comb 231 264 264 266
      | ⟨1, _⟩ =>
        dsimp only [bf16SeqMat4, bf16SeqBwdRec]
        simp only [show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega,
          show (2 : Nat) < 3 by omega, show ¬ ((3 : Nat) < 3) by omega, ↓reduceIte, Fin.mk.injEq,
          show ¬ ((0 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 1) by omega]
        exact hstep_comb 264 231 264 266
      | ⟨2, _⟩ =>
        dsimp only [bf16SeqMat4, bf16SeqBwdRec]
        simp only [show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega,
          show (2 : Nat) < 3 by omega, show ¬ ((3 : Nat) < 3) by omega, ↓reduceIte, Fin.mk.injEq,
          show ¬ ((0 : Nat) = 2) by omega, show ¬ ((1 : Nat) = 2) by omega]
        exact hstep_comb 264 264 231 266
      | ⟨3, _⟩ => exact False.elim (by exact (show ¬ (3 < 3) by decide) hj)
    · change colSum (matMul (matPow (bf16SeqMat4 (K := K)) k) bf16SeqMat4) ⟨3, by omega⟩ = _
      rw [colSum_matMul, sumN_eq_sum4, hcol0, hcol1, hcol2, hcol3]
      dsimp only [bf16SeqMat4, bf16SeqBwdRec]
      simp only [show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega,
        show (2 : Nat) < 3 by omega, show ¬ ((3 : Nat) < 3) by omega, ↓reduceIte, Fin.mk.injEq,
        show ¬ ((0 : Nat) = 3) by omega, show ¬ ((1 : Nat) = 3) by omega, show ¬ ((2 : Nat) = 3) by omega]
      exact hstep_comb 264 264 264 233

/-- **Model B2 Full-Matrix 60-Layer Forward Amplification Theorem:**
    Fixed column-order sequential BF16 normalization breaks circulant symmetry and reverses
    row-0 contraction (`0.9431×`) into net 60-layer forward amplification in `(1.066327, 1.066328)`. -/
theorem bf16SeqMat4_60layer_fwd_amplification :
    ofNat K 1066327 / ofNat K 1000000 < rowSum (matPow (bf16SeqMat4 (K := K)) 60) ⟨3, by omega⟩ ∧
    rowSum (matPow (bf16SeqMat4 (K := K)) 60) ⟨3, by omega⟩ < ofNat K 1066328 / ofNat K 1000000 := by
  rw [(bf16SeqMat4_pow_rowSum (K := K) 60).2]
  have h1e6 : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have hden : (0 : K) < ofNat K (Nat.pow 1024 60) := ofNat_pos (Nat.pow_pos (by omega))
  constructor
  · apply (div_lt_iff_pos h1e6).mpr
    rw [OrderedField.mul_comm, mul_div_assoc _ _ (ne_of_gt hden)]
    apply (lt_div_iff_pos hden).mpr
    rw [← ofNat_mul, ← ofNat_mul]
    have hnat : 1066327 * Nat.pow 1024 60 < 1000000 * (bf16SeqFwdRec 60).2 := by decide
    exact ofNat_lt_of_lt hnat
  · apply (div_lt_iff_pos hden).mpr
    rw [OrderedField.mul_comm, mul_div_assoc _ _ (ne_of_gt h1e6)]
    apply (lt_div_iff_pos h1e6).mpr
    rw [← ofNat_mul, ← ofNat_mul]
    have hnat : (bf16SeqFwdRec 60).2 * 1000000 < Nat.pow 1024 60 * 1066328 := by decide
    exact ofNat_lt_of_lt hnat

/-- **Model B2 Full-Matrix 60-Layer Backward Amplification Theorem:**
    Fixed column-order sequential BF16 normalization yields 60-layer backward amplification
    in `(1.060314, 1.060315)`. -/
theorem bf16SeqMat4_60layer_bwd_amplification :
    ofNat K 1060314 / ofNat K 1000000 < colSum (matPow (bf16SeqMat4 (K := K)) 60) ⟨0, by omega⟩ ∧
    colSum (matPow (bf16SeqMat4 (K := K)) 60) ⟨0, by omega⟩ < ofNat K 1060315 / ofNat K 1000000 := by
  rw [(bf16SeqMat4_pow_colSum (K := K) 60).1 ⟨0, by omega⟩ (by decide)]
  have h1e6 : (0 : K) < ofNat K 1000000 := ofNat_pos (by omega)
  have hden : (0 : K) < ofNat K (Nat.pow 1024 60) := ofNat_pos (Nat.pow_pos (by omega))
  constructor
  · apply (div_lt_iff_pos h1e6).mpr
    rw [OrderedField.mul_comm, mul_div_assoc _ _ (ne_of_gt hden)]
    apply (lt_div_iff_pos hden).mpr
    rw [← ofNat_mul, ← ofNat_mul]
    have hnat : 1060314 * Nat.pow 1024 60 < 1000000 * (bf16SeqBwdRec 60).1 := by decide
    exact ofNat_lt_of_lt hnat
  · apply (div_lt_iff_pos hden).mpr
    rw [OrderedField.mul_comm, mul_div_assoc _ _ (ne_of_gt h1e6)]
    apply (lt_div_iff_pos h1e6).mpr
    rw [← ofNat_mul, ← ofNat_mul]
    have hnat : (bf16SeqBwdRec 60).1 * 1000000 < Nat.pow 1024 60 * 1060315 := by decide
    exact ofNat_lt_of_lt hnat

/-! ## Section 3: Exact Minimal Underflow Thresholds (`FP8 E4M3FN` `Δ=7`, `BF16 FTZ` `Δ=88`, `BF16 IEEE` `Δ=93`) -/

theorem fp8_e4m3fn_min_pos_eq :
    (fp8E4M3FNPosValQ 0x01).toField K = 1 / ofNat K 512 := by
  have h : QRat.eqB (fp8E4M3FNPosValQ 0x01) (QRat.mkNorm (1 : Nat) 512 (by omega)) = true := by decide
  rw [QRat.eqB_sound (K := K) h, qmk_toField, ofNat_one]

theorem bf16_min_normal_eq :
    (bf16PosValQ 0x0080).toField K = 1 / ofNat K (pow2Nat 126) := by
  have h : QRat.eqB (bf16PosValQ 0x0080) (QRat.mkNorm (1 : Nat) (pow2Nat 126) (pow2Nat_pos 126)) = true := by decide
  rw [QRat.eqB_sound (K := K) h, qmk_toField, ofNat_one]

theorem bf16_min_subnormal_eq :
    (bf16PosValQ 0x0001).toField K = 1 / ofNat K (pow2Nat 133) := by
  have h : QRat.eqB (bf16PosValQ 0x0001) (QRat.mkNorm (1 : Nat) (pow2Nat 133) (pow2Nat_pos 133)) = true := by decide
  rw [QRat.eqB_sound (K := K) h, qmk_toField, ofNat_one]

/-- Exact finite rational Taylor partial sum `∑_{k=0}^{12} 7^k / k!` for `e^7`. -/
def exp7Taylor12 : QRat :=
  let rec go (k : Nat) (term acc : QRat) : QRat :=
    match k with
    | 0 => acc
    | m + 1 =>
      let idx := 13 - (m + 1)
      let nextTerm := QRat.div (QRat.mul term (QRat.mkNorm (7 : Nat) 1 (by omega)))
                               (QRat.mkNorm (idx : Int) 1 (by omega))
      go m nextTerm (QRat.add acc nextTerm)
  go 12 QRat.one QRat.one

/-- **Exact `FP8 E4M3FN` Underflow Sufficiency at `Δ = 7`:**
    `∑_{k=0}^{12} 7^k / k! > 1024 ⟹ e^{-7} < 2^{-10}`, strictly below the RNE zero-flush
    midpoint of `0x01 = 2^{-9}`. -/
theorem fp8_e4m3fn_delta7_underflow :
    ofNat K 1024 < exp7Taylor12.toField K := by
  have h : QRat.ltB (QRat.mkNorm (1024 : Nat) 1 (by omega)) exp7Taylor12 = true := by decide
  have hK := QRat.ltB_sound (K := K) h
  rw [qmk_toField, ofNat_one, div_one] at hK
  exact hK

/-- **Exact `FP8 E4M3FN` Minimality at `Δ = 6`:**
    Since `e < 2719/1000`, `(2719/1000)^6 < 1024 ⟹ e^{-6} > 2^{-10}`, so `Δ = 7` is minimal. -/
theorem fp8_e4m3fn_delta6_survives :
    powK (ofNat K 2719 / ofNat K 1000) 6 < ofNat K 1024 := by
  rw [powK_div (ofNat_ne_zero (by omega)), powK_ofNat, powK_ofNat]
  have hden : (0 : K) < ofNat K (Nat.pow 1000 6) := ofNat_pos (Nat.pow_pos (by omega))
  apply (div_lt_iff_pos hden).mpr
  rw [← ofNat_mul]
  have hnat : Nat.pow 2719 6 < 1024 * Nat.pow 1000 6 := by decide
  exact ofNat_lt_of_lt hnat

/-- **Exact `bfloat16` FTZ Underflow Sufficiency at `Δ = 88`:**
    Using `1359/500 < ∑_{k=0}^7 1/k! < e`, `(1359/500)^88 > 2^126 ⟹ e^{-88} < 2^{-126}`
    (flushed to zero under flush-to-zero mode). -/
theorem bf16_delta88_ftz_underflow :
    ofNat K (pow2Nat 126) < powK (ofNat K 1359 / ofNat K 500) 88 := by
  rw [powK_div (ofNat_ne_zero (by omega)), powK_ofNat, powK_ofNat]
  have hden : (0 : K) < ofNat K (Nat.pow 500 88) := ofNat_pos (Nat.pow_pos (by omega))
  apply (lt_div_iff_pos hden).mpr
  rw [← ofNat_mul]
  have hnat : pow2Nat 126 * Nat.pow 500 88 < Nat.pow 1359 88 := by decide
  exact ofNat_lt_of_lt hnat

/-- **Exact `bfloat16` FTZ Minimality at `Δ = 87`:**
    Using `e < 2719/1000`, `(2719/1000)^87 < 2^126 ⟹ e^{-87} > 2^{-126}`, so `Δ = 88` is minimal under FTZ. -/
theorem bf16_delta87_ftz_survives :
    powK (ofNat K 2719 / ofNat K 1000) 87 < ofNat K (pow2Nat 126) := by
  rw [powK_div (ofNat_ne_zero (by omega)), powK_ofNat, powK_ofNat]
  have hden : (0 : K) < ofNat K (Nat.pow 1000 87) := ofNat_pos (Nat.pow_pos (by omega))
  apply (div_lt_iff_pos hden).mpr
  rw [← ofNat_mul]
  have hnat : Nat.pow 2719 87 < pow2Nat 126 * Nat.pow 1000 87 := by decide
  exact ofNat_lt_of_lt hnat

/-- **Exact `bfloat16` IEEE Gradual Underflow Sufficiency at `Δ = 93`:**
    Minimum positive subnormal is `0x0001 = 2^{-133}`, so RNE flushes strictly below `2^{-134}`.
    `(1359/500)^93 > 2^134 ⟹ e^{-93} < 2^{-134}`. -/
theorem bf16_delta93_ieee_underflow :
    ofNat K (pow2Nat 134) < powK (ofNat K 1359 / ofNat K 500) 93 := by
  rw [powK_div (ofNat_ne_zero (by omega)), powK_ofNat, powK_ofNat]
  have hden : (0 : K) < ofNat K (Nat.pow 500 93) := ofNat_pos (Nat.pow_pos (by omega))
  apply (lt_div_iff_pos hden).mpr
  rw [← ofNat_mul]
  have hnat : pow2Nat 134 * Nat.pow 500 93 < Nat.pow 1359 93 := by decide
  exact ofNat_lt_of_lt hnat

/-- **Exact `bfloat16` IEEE Gradual Underflow Minimality at `Δ = 92`:**
    `(2719/1000)^92 < 2^134 ⟹ e^{-92} > 2^{-134}` (survives as a representable BF16 subnormal),
    so `Δ = 93` is the exact minimal integer threshold under IEEE gradual underflow. -/
theorem bf16_delta92_ieee_survives :
    powK (ofNat K 2719 / ofNat K 1000) 92 < ofNat K (pow2Nat 134) := by
  rw [powK_div (ofNat_ne_zero (by omega)), powK_ofNat, powK_ofNat]
  have hden : (0 : K) < ofNat K (Nat.pow 1000 92) := ofNat_pos (Nat.pow_pos (by omega))
  apply (div_lt_iff_pos hden).mpr
  rw [← ofNat_mul]
  have hnat : Nat.pow 2719 92 < pow2Nat 134 * Nat.pow 1000 92 := by decide
  exact ofNat_lt_of_lt hnat

end BF16Drift

/-! ## Section 4: Permanent Non-Birkhoff Fixed-Point Trap After Hardware Underflow -/

section UnderflowTrap

variable {K : Type u} [OrderedField K]

/-- Parametric trapped `4 × 4` matrix: rows `0, 1, 2` are `[1, 0, 0, 0]`, row `3` is `[c, d, d, d]`. -/
def trappedForm4 (c d : K) : Mat K 4 :=
  fun i j => if i.val < 3 then (if j.val = 0 then 1 else 0) else (if j.val = 0 then c else d)

/-- The `4 × 4` matrix produced after hardware underflow flushes the off-support `3 × 3`
    upper-right block of `A_adv(Δ)` to exact `0`: `trappedForm4 1 1`. -/
def trapMat4 : Mat K 4 := trappedForm4 1 1

theorem trappedForm4_colSum_zero (c d : K) :
    colSum (trappedForm4 c d) ⟨0, by omega⟩ = ofNat K 3 + c := by
  unfold colSum trappedForm4
  rw [sumN_eq_sum4]
  simp only [show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega,
    show (2 : Nat) < 3 by omega, show ¬ (3 < 3) by omega, ↓reduceIte]
  change (1 : K) + 1 + 1 + c = (0 : K) + 1 + 1 + 1 + c
  rw [OrderedField.zero_add]

theorem trappedForm4_colSum_pos (c d : K) {j : Fin 4} (hj : j.val ≠ 0) :
    colSum (trappedForm4 c d) j = d := by
  unfold colSum trappedForm4
  rw [sumN_eq_sum4]
  simp only [show (0 : Nat) < 3 by omega, show (1 : Nat) < 3 by omega,
    show (2 : Nat) < 3 by omega, show ¬ (3 < 3) by omega, hj, ↓reduceIte, OrderedField.zero_add]

/-- Exact invariance of `trappedForm4` under a full DeepSeek Sinkhorn–Knopp step `T_r ∘ T_c`:
    `(c, d) ↦ (c / (4 c + 9), (3 + c) / (4 c + 9))`. -/
theorem sinkhornStep_trappedForm4 {c d : K} (hc : 0 < c) (hd : 0 < d) :
    sinkhornStep (trappedForm4 c d) =
      trappedForm4 (c / (ofNat K 4 * c + ofNat K 9))
                   ((ofNat K 3 + c) / (ofNat K 4 * c + ofNat K 9)) := by
  have h3c_pos : 0 < ofNat K 3 + c := add_pos (ofNat_pos (by omega)) hc
  have h4c9_pos : 0 < ofNat K 4 * c + ofNat K 9 :=
    add_pos (OrderedField.mul_pos (ofNat_pos (by omega)) hc) (ofNat_pos (by omega))
  have hC : ∀ i j : Fin 4,
      colNorm (trappedForm4 c d) i j =
        if i.val < 3 then (if j.val = 0 then 1 / (ofNat K 3 + c) else 0)
        else (if j.val = 0 then c / (ofNat K 3 + c) else 1) := fun i j => by
    unfold colNorm
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj0, trappedForm4_colSum_zero]; unfold trappedForm4
      by_cases hi : i.val < 3 <;> simp [hi]
    · rw [trappedForm4_colSum_pos c d hj]; unfold trappedForm4
      by_cases hi : i.val < 3
      · simp only [hi, hj, ↓reduceIte]
        apply mul_right_cancel (ne_of_gt hd)
        rw [div_mul_cancel _ (ne_of_gt hd), zero_mul]
      · simp only [hi, hj, ↓reduceIte]; exact div_self (ne_of_gt hd)
  have hrs_lt : ∀ i : Fin 4, i.val < 3 →
      rowSum (colNorm (trappedForm4 c d)) i = 1 / (ofNat K 3 + c) := fun i hi => by
    unfold rowSum; rw [sumN_eq_sum4, hC, hC, hC, hC]
    simp only [hi, show ¬ (1 = 0) by omega, show ¬ (2 = 0) by omega,
      show ¬ (3 = 0) by omega, ↓reduceIte, add_zero]
  have hrs_3 : rowSum (colNorm (trappedForm4 c d)) ⟨3, by omega⟩ =
      (ofNat K 4 * c + ofNat K 9) / (ofNat K 3 + c) := by
    unfold rowSum; rw [sumN_eq_sum4, hC, hC, hC, hC]
    simp only [show ¬ (3 < 3) by omega, show ¬ (1 = 0) by omega,
      show ¬ (2 = 0) by omega, show ¬ (3 = 0) by omega, ↓reduceIte]
    apply mul_right_cancel (ne_of_gt h3c_pos)
    rw [right_distrib, right_distrib, right_distrib,
        div_mul_cancel _ (ne_of_gt h3c_pos), div_mul_cancel _ (ne_of_gt h3c_pos),
        OrderedField.one_mul]
    have e3 : (ofNat K 3 + c) + (ofNat K 3 + c) + (ofNat K 3 + c) =
        ofNat K 3 * (ofNat K 3 + c) := by
      change (ofNat K 3 + c) + (ofNat K 3 + c) + (ofNat K 3 + c) =
        ((0 : K) + 1 + 1 + 1) * (ofNat K 3 + c)
      rw [OrderedField.zero_add]; simp only [right_distrib, OrderedField.one_mul]
    have hre : c + (ofNat K 3 + c) + (ofNat K 3 + c) + (ofNat K 3 + c) =
        c + ((ofNat K 3 + c) + (ofNat K 3 + c) + (ofNat K 3 + c)) := by ac_rfl
    rw [hre, e3, OrderedField.left_distrib, ← ofNat_mul]
    have h4 : ofNat K 4 * c = c + ofNat K 3 * c := by
      have : ofNat K 4 = ofNat K 3 + 1 := rfl
      rw [this, right_distrib, OrderedField.one_mul, OrderedField.add_comm]
    rw [h4]; ac_rfl
  funext i j
  unfold sinkhornStep rowNorm
  by_cases hi : i.val < 3
  · rw [hrs_lt i hi, hC]; unfold trappedForm4
    have hden_pos : 0 < 1 / (ofNat K 3 + c) := div_pos OrderedField.zero_lt_one h3c_pos
    by_cases hj : j.val = 0
    · simp only [hi, hj, ↓reduceIte]; exact div_self (ne_of_gt hden_pos)
    · simp only [hi, hj, ↓reduceIte]
      apply mul_right_cancel (ne_of_gt hden_pos)
      rw [div_mul_cancel _ (ne_of_gt hden_pos), zero_mul]
  · have hi3 : i = ⟨3, by omega⟩ := Fin.ext (show i.val = 3 by have := i.isLt; omega)
    rw [hi3, hrs_3, hC]; unfold trappedForm4
    have hden_pos : 0 < (ofNat K 4 * c + ofNat K 9) / (ofNat K 3 + c) := div_pos h4c9_pos h3c_pos
    by_cases hj : j.val = 0
    · simp only [show ¬ (3 < 3) by omega, hj, ↓reduceIte]
      apply mul_right_cancel (ne_of_gt hden_pos)
      rw [div_mul_cancel _ (ne_of_gt hden_pos),
          div_mul_div (ne_of_gt h4c9_pos) (ne_of_gt h3c_pos)]
      apply mul_right_cancel (ne_of_gt (OrderedField.mul_pos h4c9_pos h3c_pos))
      rw [div_mul_cancel _ (ne_of_gt (OrderedField.mul_pos h4c9_pos h3c_pos))]
      have hre : c / (ofNat K 3 + c) * ((ofNat K 4 * c + ofNat K 9) * (ofNat K 3 + c)) =
          (c / (ofNat K 3 + c) * (ofNat K 3 + c)) * (ofNat K 4 * c + ofNat K 9) := by ac_rfl
      rw [hre, div_mul_cancel _ (ne_of_gt h3c_pos)]
    · simp only [show ¬ (3 < 3) by omega, hj, ↓reduceIte]
      apply mul_right_cancel (ne_of_gt hden_pos)
      rw [div_mul_cancel _ (ne_of_gt hden_pos),
          div_mul_div (ne_of_gt h4c9_pos) (ne_of_gt h3c_pos),
          OrderedField.mul_comm (ofNat K 3 + c) (ofNat K 4 * c + ofNat K 9),
          div_self (ne_of_gt (OrderedField.mul_pos h4c9_pos h3c_pos))]

/-- Explicit `t = 1` iterate of `trapMat4`: row 3 becomes `[1/13, 4/13, 4/13, 4/13]`. -/
theorem sinkhornStep_trapMat4 :
    sinkhornStep (trapMat4 (K := K)) = trappedForm4 (1 / ofNat K 13) (ofNat K 4 / ofNat K 13) := by
  unfold trapMat4
  rw [sinkhornStep_trappedForm4 OrderedField.zero_lt_one OrderedField.zero_lt_one]
  have h13 : ofNat K 4 * 1 + ofNat K 9 = ofNat K 13 := by rw [mul_one, ← ofNat_add]
  have h4 : ofNat K 3 + 1 = ofNat K 4 := rfl
  rw [h13, h4]

/-- **Permanent Non-Birkhoff Fixed-Point Trap Theorem (`underflow_sinkhorn_permanent_trap`):**
    For EVERY `t : Nat`, `3 < colSum (sinkhornIter trapMat4 t) 0`: once hardware underflow flushes
    the `3 × 3` off-support block to exact `0`, NO finite number of Sinkhorn–Knopp iterations can
    ever restore double stochasticity or drop backward Amax gain below `3`. -/
theorem underflow_sinkhorn_permanent_trap (t : Nat) :
    ofNat K 3 < colSum (sinkhornIter (trapMat4 (K := K)) t) ⟨0, by omega⟩ := by
  have hinv : ∀ k : Nat, ∃ c d : K, 0 < c ∧ 0 < d ∧
      sinkhornIter (trapMat4 (K := K)) k = trappedForm4 c d := by
    intro k
    induction k with
    | zero => exact ⟨1, 1, OrderedField.zero_lt_one, OrderedField.zero_lt_one, rfl⟩
    | succ r ih =>
      obtain ⟨c, d, hc, hd, heq⟩ := ih
      have h4c9 : 0 < ofNat K 4 * c + ofNat K 9 :=
        add_pos (OrderedField.mul_pos (ofNat_pos (by omega)) hc) (ofNat_pos (by omega))
      have h3c : 0 < ofNat K 3 + c := add_pos (ofNat_pos (by omega)) hc
      refine ⟨c / (ofNat K 4 * c + ofNat K 9), (ofNat K 3 + c) / (ofNat K 4 * c + ofNat K 9),
              div_pos hc h4c9, div_pos h3c h4c9, ?_⟩
      change sinkhornStep (sinkhornIter (trapMat4 (K := K)) r) = _
      rw [heq, sinkhornStep_trappedForm4 hc hd]
  obtain ⟨c, d, hc, _, heq⟩ := hinv t
  rw [heq, trappedForm4_colSum_zero]
  have h := add_lt_add_left hc (ofNat K 3)
  rw [add_zero] at h
  exact h

end UnderflowTrap

end MHCCert
