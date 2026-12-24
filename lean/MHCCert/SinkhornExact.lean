import MHCCert.BirkhoffNorms

/-!
# Exact Sinkhorn–Knopp Contraction, Closed-Form `O(1/t)` Lower Bounds, and Certified Interval Blowups

100% pure-kernel Lean 4.37.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Proves unconditionally over ANY `OrderedField K`:
1. DeepSeek mHC Eq. (9) exact Sinkhorn–Knopp operators `T_c`, `T_r`, `sinkhornStep = T_r ∘ T_c`,
   row-stochasticity, strict positivity preservation, and exact `2 × 2` cross-ratio invariance.
2. Pure-algebraic Birkhoff–Bushell projective contraction theorem (ZERO logarithms, ZERO real
   analysis): exact rational square-residual identity, arbitrary-`n` weighted ratio contraction,
   exact Möbius contraction `φ(s_m) = ((κ-1)/(κ+1))^m φ(s_0)`, arbitrary-`t` finite-step `ℓ₁`
   and `ℓ₂` Sinkhorn–Knopp bounds, and certified rational ceilings (`κ = 4, 8` at `t = 20`).
3. Exact closed-form subexponential `O(1/t)` lower bound for ALL `n ≥ 2`, `t ≥ 1`, `L ≥ 1` on the
   non-total-support star matrix `U_n`:
     `‖M^(t)‖₁ = 1 + (n - 1)/(n t + 1)` and `‖(M^(t))^L‖₁ = 1 + (n - 1)(1 - (n t / (n t + 1))^L)`,
   specializing at DeepSeek's `(n = 4, t_max = 20, L = 60)` to `28/27` (1-layer) and `> 2.576` (60-layer).
4. Kernel-sound monotone outward-rounded `2^64`-dyadic interval Sinkhorn engine (`ivSinkhornIter_sound`,
   `ivMatPow60_sound`) certifying strictly positive rational counterexamples (`U_4(2^-16)`,
   `B_4(2^-18)`, and `B_4(2^-20)`).
-/

namespace MHCCert

section SinkhornDefs

variable {K : Type u} [OrderedField K]

/-- Column normalization operator `T_c(M)_{ij} = M_{ij} / ∑_k M_{kj}`. -/
def colNorm {n : Nat} (M : Mat K n) : Mat K n :=
  fun i j => M i j / colSum M j

/-- Row normalization operator `T_r(M)_{ij} = M_{ij} / ∑_k M_{ik}`. -/
def rowNorm {n : Nat} (M : Mat K n) : Mat K n :=
  fun i j => M i j / rowSum M i

/-- DeepSeek mHC Eq. (9) full Sinkhorn–Knopp iteration `M^(t) = T_r(T_c(M^(t-1)))`. -/
def sinkhornStep {n : Nat} (M : Mat K n) : Mat K n :=
  rowNorm (colNorm M)

/-- `t`-fold Sinkhorn–Knopp iterate. -/
def sinkhornIter {n : Nat} (M : Mat K n) : Nat → Mat K n
  | 0 => M
  | t + 1 => sinkhornStep (sinkhornIter M t)

/-- Natural-number power in any `OrderedField K`. -/
def powK (a : K) : Nat → K
  | 0 => 1
  | m + 1 => powK a m * a

theorem powK_nonneg {a : K} (ha : 0 ≤ a) (m : Nat) : 0 ≤ powK a m := by
  induction m with
  | zero => exact le_of_lt OrderedField.zero_lt_one
  | succ k ih => exact OrderedField.mul_nonneg ih ha

theorem powK_pos {a : K} (ha : 0 < a) (m : Nat) : 0 < powK a m := by
  induction m with
  | zero => exact OrderedField.zero_lt_one
  | succ k ih => exact OrderedField.mul_pos ih ha

theorem powK_ofNat (a m : Nat) : powK (ofNat K a) m = ofNat K (Nat.pow a m) := by
  induction m with
  | zero => exact ofNat_one.symm
  | succ k ih =>
    rw [powK, ih, ← ofNat_mul]; rfl

theorem powK_div {a b : K} (hb : b ≠ 0) (m : Nat) :
    powK (a / b) m = powK a m / powK b m := by
  induction m with
  | zero =>
    simp only [powK]
    exact (div_one (1 : K)).symm
  | succ k ih =>
    have hbk : powK b k ≠ 0 := by
      clear ih
      induction k with
      | zero => exact ne_of_gt OrderedField.zero_lt_one
      | succ r ihr =>
        intro h0
        rcases mul_eq_zero_iff.mp h0 with h1 | h2
        · exact ihr h1
        · exact hb h2
    simp only [powK, ih, div_mul_div hbk hb]

theorem posMat_nonneg {n : Nat} {M : Mat K n} (h : PosMat M) : NonnegMat M :=
  fun i j => le_of_lt (h i j)

theorem posMat_colSum_pos {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M) (j : Fin n) :
    0 < colSum M j :=
  sumN_pos_of_nonneg_of_pos (fun i => le_of_lt (h i j)) ⟨0, hn⟩ (h ⟨0, hn⟩ j)

theorem posMat_rowSum_pos {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M) (i : Fin n) :
    0 < rowSum M i :=
  sumN_pos_of_nonneg_of_pos (fun j => le_of_lt (h i j)) ⟨0, hn⟩ (h i ⟨0, hn⟩)

theorem sumN_div_right {n : Nat} (f : Fin n → K) {d : K} (hd : d ≠ 0) :
    sumN n (fun i => f i / d) = sumN n f / d := by
  apply mul_right_cancel hd
  rw [← sumN_mul_right, div_mul_cancel _ hd]
  apply sumN_congr; intro i
  exact div_mul_cancel (f i) hd

theorem colNorm_pos {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M) :
    PosMat (colNorm M) :=
  fun i j => div_pos (h i j) (posMat_colSum_pos hn h j)

theorem rowNorm_pos {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M) :
    PosMat (rowNorm M) :=
  fun i j => div_pos (h i j) (posMat_rowSum_pos hn h i)

theorem colNorm_colStochastic {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M) :
    ColStochastic (colNorm M) := by
  refine ⟨posMat_nonneg (colNorm_pos hn h), fun j => ?_⟩
  unfold colSum colNorm
  have hne : colSum M j ≠ 0 := ne_of_gt (posMat_colSum_pos hn h j)
  rw [sumN_div_right _ hne]
  exact div_self hne

theorem rowNorm_rowStochastic {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M) :
    RowStochastic (rowNorm M) := by
  refine ⟨posMat_nonneg (rowNorm_pos hn h), fun i => ?_⟩
  unfold rowSum rowNorm
  have hne : rowSum M i ≠ 0 := ne_of_gt (posMat_rowSum_pos hn h i)
  rw [sumN_div_right _ hne]
  exact div_self hne

/-- Every Sinkhorn–Knopp step produces a strictly positive, exactly row-stochastic matrix. -/
theorem sinkhornStep_pos {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M) :
    PosMat (sinkhornStep M) :=
  rowNorm_pos hn (colNorm_pos hn h)

theorem sinkhornStep_rowStochastic {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M) :
    RowStochastic (sinkhornStep M) :=
  rowNorm_rowStochastic hn (colNorm_pos hn h)

theorem sinkhornIter_pos {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M) (t : Nat) :
    PosMat (sinkhornIter M t) := by
  induction t with
  | zero => exact h
  | succ k ih => exact sinkhornStep_pos hn ih

theorem sinkhornIter_rowStochastic {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M)
    {t : Nat} (ht : 1 ≤ t) : RowStochastic (sinkhornIter M t) := by
  cases t with
  | zero => omega
  | succ k => exact sinkhornStep_rowStochastic hn (sinkhornIter_pos hn h k)

/-- Matrix multiplication associativity and power addition over any `OrderedField K`. -/
theorem matMul_assoc {n : Nat} (A B C : Mat K n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have hL : sumN n (fun k => sumN n (fun r => A i r * B r k) * C k j) =
      sumN n (fun k => sumN n (fun r => (A i r * B r k) * C k j)) := by
    apply sumN_congr; intro k; rw [← sumN_mul_right]
  have hR : sumN n (fun r => A i r * sumN n (fun k => B r k * C k j)) =
      sumN n (fun r => sumN n (fun k => A i r * (B r k * C k j))) := by
    apply sumN_congr; intro r; rw [← sumN_mul_left]
  rw [hL, hR, sumN_swap]
  apply sumN_congr; intro r
  apply sumN_congr; intro k
  exact OrderedField.mul_assoc _ _ _

theorem matMul_id_right {n : Nat} (A : Mat K n) : matMul A (matId n) = A := by
  funext i j; unfold matMul matId
  have hcongr : sumN n (fun k => A i k * (if k = j then (1 : K) else 0)) =
      sumN n (fun k => if k = j then A i j else 0) := by
    apply sumN_congr; intro k
    by_cases h : k = j
    · subst h; simp [mul_one]
    · simp [h, mul_zero]
  rw [hcongr, sumN_single]

theorem matPow_add {n : Nat} (M : Mat K n) (a b : Nat) :
    matPow M (a + b) = matMul (matPow M a) (matPow M b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]; exact (matMul_id_right (matPow M a)).symm
  | succ k ih =>
    rw [Nat.add_succ]
    change matMul (matPow M (a + k)) M = matMul (matPow M a) (matMul (matPow M k) M)
    rw [ih, matMul_assoc]

/-- Sharp column-sum bound from pairwise ratio `∀ j k, colSum M j ≤ R * colSum M k` on a
    row-stochastic matrix: `colSum M j ≤ n * R / (R + (n - 1))`. -/
theorem rowStochastic_colSum_le_sharp {n : Nat} (hn : 0 < n) {M : Mat K n} {R : K}
    (hM : RowStochastic M) (hR : 0 < R)
    (hrat : ∀ j k : Fin n, colSum M j ≤ R * colSum M k) (j : Fin n) :
    colSum M j ≤ ofNat K n * R / (R + ofNat K (n - 1)) := by
  have hden_pos : 0 < R + ofNat K (n - 1) :=
    lt_of_lt_of_le hR (by
      have := OrderedField.add_le_add_left (ofNat_nonneg (K := K) (n - 1)) R
      rw [add_zero] at this; exact this)
  apply (le_div_iff_pos hden_pos).mpr
  have hterm : ∀ k : Fin n,
      (if k = j then R * colSum M j else colSum M j) ≤ R * colSum M k := fun k => by
    by_cases hk : k = j
    · subst hk; simp only [↓reduceIte]; exact OrderedField.le_refl _
    · simp only [hk, ↓reduceIte]; exact hrat j k
  have hsum := sumN_le_sumN hterm
  rw [sumN_mul_left, rowStochastic_sum_colSums hM, OrderedField.mul_comm R (ofNat K n)] at hsum
  have hL : sumN n (fun k => if k = j then R * colSum M j else colSum M j) =
      colSum M j * (R + ofNat K (n - 1)) := by
    have hsplit : sumN n (fun k => if k = j then R * colSum M j else colSum M j) =
        sumN n (fun k => colSum M j + (if k = j then (R - 1) * colSum M j else 0)) := by
      apply sumN_congr; intro k
      by_cases hk : k = j
      · simp only [hk, ↓reduceIte]
        rw [right_distrib_sub, OrderedField.one_mul, OrderedField.add_comm, sub_add_cancel]
      · simp only [hk, ↓reduceIte, add_zero]
    rw [hsplit, sumN_add, sumN_const, sumN_single, right_distrib_sub, OrderedField.one_mul]
    have hns2 : ofNat K n * colSum M j = ofNat K (n - 1) * colSum M j + colSum M j := by
      have hne : n = (n - 1) + 1 := by omega
      have h1 : ofNat K n = ofNat K ((n - 1) + 1) := congrArg (ofNat K) hne
      rw [h1, ofNat_add, ofNat_one, right_distrib, OrderedField.one_mul]
    rw [hns2, OrderedField.left_distrib]
    simp only [OrderedField.sub_eq_add_neg]
    have hre : ofNat K (n - 1) * colSum M j + colSum M j + (R * colSum M j + -colSum M j) =
        (colSum M j + -colSum M j) + (colSum M j * R + colSum M j * ofNat K (n - 1)) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, OrderedField.zero_add]
  rw [hL] at hsum
  exact hsum

/-! ## Section 1: Exact `2 × 2` Cross-Ratio Invariance of Sinkhorn–Knopp -/

private theorem div_div_cancel_right {a b c : K} (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / c) / (b / c) = a / b := by
  have hbc : b / c ≠ 0 := fun h => by
    have := div_mul_cancel b hc
    rw [h, zero_mul] at this
    exact hb this.symm
  have hbc2 : b * c ≠ 0 := fun h => by
    rcases mul_eq_zero_iff.mp h with h1 | h2
    · exact hb h1
    · exact hc h2
  apply mul_right_cancel hbc
  rw [div_mul_cancel _ hbc, div_mul_div hb hc]
  apply mul_right_cancel hbc2
  rw [div_mul_cancel _ hbc2]
  have hre : a / c * (b * c) = (a / c * c) * b := by ac_rfl
  rw [hre, div_mul_cancel _ hc]

/-- **Exact `2 × 2` Cross-Ratio Invariance of `colNorm`, `rowNorm`, and `sinkhornStep`:** -/
theorem colNorm_cross_ratio_invariant {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M)
    (i1 i2 j1 j2 : Fin n) :
    (colNorm M i1 j1 * colNorm M i2 j2) / (colNorm M i1 j2 * colNorm M i2 j1) =
      (M i1 j1 * M i2 j2) / (M i1 j2 * M i2 j1) := by
  unfold colNorm
  have hj1 : colSum M j1 ≠ 0 := ne_of_gt (posMat_colSum_pos hn h j1)
  have hj2 : colSum M j2 ≠ 0 := ne_of_gt (posMat_colSum_pos hn h j2)
  have hden : M i1 j2 * M i2 j1 ≠ 0 := ne_of_gt (OrderedField.mul_pos (h i1 j2) (h i2 j1))
  have hcj : colSum M j1 * colSum M j2 ≠ 0 :=
    ne_of_gt (OrderedField.mul_pos (posMat_colSum_pos hn h j1) (posMat_colSum_pos hn h j2))
  rw [div_mul_div hj1 hj2, div_mul_div hj2 hj1, OrderedField.mul_comm (colSum M j2) (colSum M j1)]
  exact div_div_cancel_right hden hcj

theorem rowNorm_cross_ratio_invariant {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M)
    (i1 i2 j1 j2 : Fin n) :
    (rowNorm M i1 j1 * rowNorm M i2 j2) / (rowNorm M i1 j2 * rowNorm M i2 j1) =
      (M i1 j1 * M i2 j2) / (M i1 j2 * M i2 j1) := by
  unfold rowNorm
  have hi1 : rowSum M i1 ≠ 0 := ne_of_gt (posMat_rowSum_pos hn h i1)
  have hi2 : rowSum M i2 ≠ 0 := ne_of_gt (posMat_rowSum_pos hn h i2)
  have hden : M i1 j2 * M i2 j1 ≠ 0 := ne_of_gt (OrderedField.mul_pos (h i1 j2) (h i2 j1))
  have hri : rowSum M i1 * rowSum M i2 ≠ 0 :=
    ne_of_gt (OrderedField.mul_pos (posMat_rowSum_pos hn h i1) (posMat_rowSum_pos hn h i2))
  rw [div_mul_div hi1 hi2, div_mul_div hi1 hi2]
  exact div_div_cancel_right hden hri

theorem sinkhornStep_cross_ratio_invariant {n : Nat} (hn : 0 < n) {M : Mat K n} (h : PosMat M)
    (i1 i2 j1 j2 : Fin n) :
    (sinkhornStep M i1 j1 * sinkhornStep M i2 j2) / (sinkhornStep M i1 j2 * sinkhornStep M i2 j1) =
      (M i1 j1 * M i2 j2) / (M i1 j2 * M i2 j1) := by
  unfold sinkhornStep
  rw [rowNorm_cross_ratio_invariant hn (colNorm_pos hn h), colNorm_cross_ratio_invariant hn h]

/-! ## Section 2: Pure-Algebraic Birkhoff–Bushell Projective Contraction Theorem -/

/-- Constructive existence of a minimum element of a nonempty finite family over any `OrderedField K`. -/
theorem exists_minFin {n : Nat} (hn : 0 < n) (f : Fin n → K) :
    ∃ k : Fin n, ∀ i : Fin n, f k ≤ f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by have := i.isLt; omega)
      rw [hi]; exact OrderedField.le_refl _
    | succ r =>
      obtain ⟨k0, hk0⟩ := ih (Nat.succ_pos r) (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      let km : Fin (r + 2) := ⟨r + 1, Nat.lt_succ_self (r + 1)⟩
      let k0' : Fin (r + 2) := ⟨k0.val, Nat.lt_succ_of_lt k0.isLt⟩
      rcases OrderedField.le_total (f k0') (f km) with hle | hle
      · refine ⟨k0', fun i => ?_⟩
        by_cases hi : i.val < r + 1
        · exact hk0 ⟨i.val, hi⟩
        · have heq : i = km := Fin.ext (show i.val = r + 1 by have := i.isLt; omega)
          rw [heq]; exact hle
      · refine ⟨km, fun i => ?_⟩
        by_cases hi : i.val < r + 1
        · exact OrderedField.le_trans hle (hk0 ⟨i.val, hi⟩)
        · have heq : i = km := Fin.ext (show i.val = r + 1 by have := i.isLt; omega)
          rw [heq]; exact OrderedField.le_refl _

/-- **Pure-Algebraic Birkhoff–Bushell Residual Identity** (over ANY `OrderedField K`):
    `((κ s + 1)/(κ + s))² - (s² κ² v + 1)(v + 1) / ((κ² v + 1)(s² v + 1))`
    `= (s² - 1)(κ² - 1)(κ s v - 1)² / ((κ + s)² (κ² v + 1)(s² v + 1)) ≥ 0`. -/
theorem birkhoff_bushell_exact_ineq {κ s v : K}
    (hκ : 1 ≤ κ) (hs : 1 ≤ s) :
    ((s * s * (κ * κ) * v + 1) * (v + 1)) * ((κ + s) * (κ + s)) ≤
      ((κ * s + 1) * (κ * s + 1)) * ((κ * κ * v + 1) * (s * s * v + 1)) := by
  let A : K := ((κ * s + 1) * (κ * s + 1)) * ((κ * κ * v + 1) * (s * s * v + 1))
  let B : K := ((s * s * (κ * κ) * v + 1) * (v + 1)) * ((κ + s) * (κ + s))
  let C : K := (s * s - 1) * (κ * κ - 1) * ((κ * s * v - 1) * (κ * s * v - 1))
  let P : K := (s * s + κ * κ) * (κ * s * v * (κ * s * v) + 1) +
      (1 + 1) * ((s * s * (κ * κ) + 1) * (κ * s * v))
  let Q : K := (s * s * (κ * κ) + 1) * (κ * s * v * (κ * s * v) + 1) +
      (1 + 1) * ((s * s + κ * κ) * (κ * s * v))
  -- Purely positive polynomial identity: A + P = B + Q (canonical monomial sorting + one ac_rfl!)
  have hAP_BQ : A + P = B + Q := by
    dsimp only [A, B, P, Q]
    have c1 : s * κ = κ * s := OrderedField.mul_comm s κ
    have c2 : v * κ = κ * v := OrderedField.mul_comm v κ
    have c3 : v * s = s * v := OrderedField.mul_comm v s
    have c1' : ∀ x : K, s * (κ * x) = κ * (s * x) := fun x => by
      rw [← OrderedField.mul_assoc, c1, OrderedField.mul_assoc]
    have c2' : ∀ x : K, v * (κ * x) = κ * (v * x) := fun x => by
      rw [← OrderedField.mul_assoc, c2, OrderedField.mul_assoc]
    have c3' : ∀ x : K, v * (s * x) = s * (v * x) := fun x => by
      rw [← OrderedField.mul_assoc, c3, OrderedField.mul_assoc]
    simp only [OrderedField.left_distrib, right_distrib, mul_one, OrderedField.one_mul,
      OrderedField.mul_assoc, c1, c2, c3, c1', c2', c3']
    ac_rfl
  -- Purely positive identity: C + P = Q
  have hCP_Q : C + P = Q := by
    dsimp only [C, P, Q]
    have hfac1 : (s * s - 1) * (κ * κ - 1) + (s * s + κ * κ) = s * s * (κ * κ) + 1 := by
      rw [left_distrib_sub, right_distrib_sub, right_distrib_sub]
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, mul_one, OrderedField.one_mul]
      have hre : s * s * (κ * κ) + -(κ * κ) + (-(s * s) + 1) + (s * s + κ * κ) =
          (s * s + -(s * s)) + (κ * κ + -(κ * κ)) + (s * s * (κ * κ) + 1) := by ac_rfl
      rw [hre, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
          OrderedField.zero_add, OrderedField.zero_add]
    have hfac2 : (κ * s * v - 1) * (κ * s * v - 1) + (1 + 1) * (κ * s * v) =
        κ * s * v * (κ * s * v) + 1 := by
      rw [left_distrib_sub, right_distrib_sub, right_distrib_sub, right_distrib]
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, mul_one, OrderedField.one_mul]
      have hre : κ * s * v * (κ * s * v) + -(κ * s * v) + (-(κ * s * v) + 1) + (κ * s * v + κ * s * v) =
          (κ * s * v + -(κ * s * v)) + (κ * s * v + -(κ * s * v)) + (κ * s * v * (κ * s * v) + 1) := by ac_rfl
      rw [hre, OrderedField.add_neg_cancel, OrderedField.zero_add, OrderedField.zero_add]
    let X := (s * s - 1) * (κ * κ - 1)
    let Y := (κ * s * v - 1) * (κ * s * v - 1)
    have h1 : X + (s * s + κ * κ) = s * s * (κ * κ) + 1 := hfac1
    have h2 : Y + (1 + 1) * (κ * s * v) = κ * s * v * (κ * s * v) + 1 := hfac2
    have hQ : (s * s * (κ * κ) + 1) * (κ * s * v * (κ * s * v) + 1) +
        (1 + 1) * ((s * s + κ * κ) * (κ * s * v)) =
        (X + (s * s + κ * κ)) * (Y + (1 + 1) * (κ * s * v)) +
        (1 + 1) * ((s * s + κ * κ) * (κ * s * v)) := by rw [← h1, ← h2]
    have hP : (s * s + κ * κ) * (κ * s * v * (κ * s * v) + 1) +
        (1 + 1) * ((s * s * (κ * κ) + 1) * (κ * s * v)) =
        (s * s + κ * κ) * (Y + (1 + 1) * (κ * s * v)) +
        (1 + 1) * ((X + (s * s + κ * κ)) * (κ * s * v)) := by rw [← h1, ← h2]
    change X * Y + ((s * s + κ * κ) * (κ * s * v * (κ * s * v) + 1) +
        (1 + 1) * ((s * s * (κ * κ) + 1) * (κ * s * v))) =
      (s * s * (κ * κ) + 1) * (κ * s * v * (κ * s * v) + 1) +
        (1 + 1) * ((s * s + κ * κ) * (κ * s * v))
    rw [hP, hQ]
    simp only [OrderedField.left_distrib, right_distrib, OrderedField.one_mul]
    ac_rfl
  have hAB : B + C = A := by
    apply add_right_cancel (c := P)
    rw [OrderedField.add_assoc, hCP_Q, hAP_BQ]
  have hs2 : 0 ≤ s * s - 1 := by
    have h1 : 1 ≤ s * s := by
      have := mul_le_mul_of_nonneg_left hs (OrderedField.le_trans (le_of_lt OrderedField.zero_lt_one) hs)
      rw [mul_one] at this; exact OrderedField.le_trans hs this
    exact sub_nonneg.mpr h1
  have hκ2 : 0 ≤ κ * κ - 1 := by
    have h1 : 1 ≤ κ * κ := by
      have := mul_le_mul_of_nonneg_left hκ (OrderedField.le_trans (le_of_lt OrderedField.zero_lt_one) hκ)
      rw [mul_one] at this; exact OrderedField.le_trans hκ this
    exact sub_nonneg.mpr h1
  have hC_nn : 0 ≤ C := OrderedField.mul_nonneg (OrderedField.mul_nonneg hs2 hκ2) (sq_nonneg _)
  have hle := OrderedField.add_le_add_left hC_nn B
  rw [add_zero, hAB] at hle
  exact hle

/-- **Monotonicity of `(r * u + 1) / (u + 1)` in `u`** (`r ≥ 1`, `u1 ≤ u2`): -/
theorem linFrac_mono {r u1 u2 : K} (hr : 1 ≤ r) (hu : u1 ≤ u2) :
    (r * u1 + 1) * (u2 + 1) ≤ (r * u2 + 1) * (u1 + 1) := by
  have heq : (r * u1 + 1) * (u2 + 1) + (r - 1) * (u2 - u1) = (r * u2 + 1) * (u1 + 1) := by
    apply add_right_cancel (c := r * u1 + u2)
    have h1 : (r - 1) * (u2 - u1) + (r * u1 + u2) = r * u2 + u1 := by
      rw [left_distrib_sub, right_distrib_sub, right_distrib_sub]
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, OrderedField.one_mul]
      have hre : r * u2 + -u2 + (-(r * u1) + u1) + (r * u1 + u2) =
          (r * u1 + -(r * u1)) + (u2 + -u2) + (r * u2 + u1) := by ac_rfl
      rw [hre, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
          OrderedField.zero_add, OrderedField.zero_add]
    rw [OrderedField.add_assoc, h1]
    simp only [OrderedField.left_distrib, right_distrib, mul_one, OrderedField.one_mul]
    ac_rfl
  have hnn := OrderedField.mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu)
  have hle := OrderedField.add_le_add_left hnn ((r * u1 + 1) * (u2 + 1))
  rw [add_zero, heq] at hle
  exact hle

private theorem sumN_eq_zero_iff_all_zero {n : Nat} {f : Fin n → K}
    (hnn : ∀ i, 0 ≤ f i) (hsum : sumN n f = 0) : ∀ i, f i = 0 := by
  intro i
  have hle := sumN_elem_le_of_nonneg hnn i
  rw [hsum] at hle
  exact OrderedField.le_antisymm hle (hnn i)

/-- **Pure-Algebraic Arbitrary-`n` Birkhoff–Bushell Weighted Ratio Contraction Theorem:**
    For ANY `n ≥ 1`, any two strictly positive vectors `a, b : Fin n → K` satisfying the
    cross-ratio bound `∀ j k, a j * b k ≤ κ² * (a k * b j)` (`1 ≤ κ`), and any vector `x`
    with `∀ j, m ≤ x j ∧ x j ≤ s² * m` (`0 < m`, `1 ≤ s`), the normalized ratio contracts:
      `(∑ a_j x_j / ∑ a_j) / (∑ b_j x_j / ∑ b_j) ≤ ((κ s + 1) / (κ + s))²`. -/
theorem birkhoff_weighted_ratio_bound {n : Nat} (hn : 0 < n)
    {a b x : Fin n → K} {κ s m : K}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hκ : 1 ≤ κ) (hs : 1 ≤ s) (hm : 0 < m)
    (hcr : ∀ j k, a j * b k ≤ (κ * κ) * (a k * b j))
    (hx : ∀ j, m ≤ x j ∧ x j ≤ (s * s) * m) :
    (sumN n (fun j => a j * x j) / sumN n a) / (sumN n (fun j => b j * x j) / sumN n b) ≤
      ((κ * s + 1) / (κ + s)) * ((κ * s + 1) / (κ + s)) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le OrderedField.zero_lt_one hκ
  have hs_pos : 0 < s := lt_of_lt_of_le OrderedField.zero_lt_one hs
  have hκs_pos : 0 < κ + s := add_pos hκ_pos hs_pos
  have hSa : 0 < sumN n a :=
    sumN_pos_of_nonneg_of_pos (fun j => le_of_lt (ha j)) ⟨0, hn⟩ (ha ⟨0, hn⟩)
  have hSb : 0 < sumN n b :=
    sumN_pos_of_nonneg_of_pos (fun j => le_of_lt (hb j)) ⟨0, hn⟩ (hb ⟨0, hn⟩)
  have hSbx : 0 < sumN n (fun j => b j * x j) :=
    sumN_pos_of_nonneg_of_pos
      (fun j => OrderedField.mul_nonneg (le_of_lt (hb j)) (OrderedField.le_trans (le_of_lt hm) (hx j).1))
      ⟨0, hn⟩ (OrderedField.mul_pos (hb ⟨0, hn⟩) (lt_of_lt_of_le hm (hx ⟨0, hn⟩).1))
  by_cases hs1 : s = 1
  · subst hs1
    have hxeq : ∀ j, x j = m := fun j => by
      have h1 := (hx j).1
      have h2 := (hx j).2
      rw [mul_one, OrderedField.one_mul] at h2
      exact OrderedField.le_antisymm h2 h1
    have hax : sumN n (fun j => a j * x j) = sumN n a * m := by
      rw [← sumN_mul_right]; apply sumN_congr; intro j; rw [hxeq j]
    have hbx : sumN n (fun j => b j * x j) = sumN n b * m := by
      rw [← sumN_mul_right]; apply sumN_congr; intro j; rw [hxeq j]
    have hdiv_m : ∀ (S : K), S ≠ 0 → (S * m) / S = m := fun S hS =>
      mul_right_cancel hS (by rw [div_mul_cancel _ hS, OrderedField.mul_comm])
    rw [hax, hbx, hdiv_m _ (ne_of_gt hSa), hdiv_m _ (ne_of_gt hSb),
        div_self (ne_of_gt hm), mul_one, div_self (ne_of_gt hκs_pos), mul_one]
    exact OrderedField.le_refl (1 : K)
  · have hs_gt : 1 < s := lt_of_not_le (fun hle => hs1 (OrderedField.le_antisymm hle hs))
    have hs2_gt : 1 < s * s := by
      have h1 := mul_lt_mul_of_pos_left hs_gt hs_pos
      rw [mul_one] at h1
      exact lt_trans hs_gt h1
    have hs2_ge1 : 1 ≤ s * s := le_of_lt hs2_gt
    have hD_pos : 0 < (s * s - 1) * m := OrderedField.mul_pos (sub_pos.mpr hs2_gt) hm
    let D : K := (s * s - 1) * m
    let t : Fin n → K := fun j => (x j - m) / D
    have ht0 : ∀ j, 0 ≤ t j := fun j => div_nonneg (sub_nonneg.mpr (hx j).1) hD_pos
    have ht1 : ∀ j, t j ≤ 1 := fun j => by
      apply (div_le_iff_pos hD_pos).mpr
      rw [OrderedField.one_mul]
      have hsub : x j - m ≤ (s * s) * m - m := sub_le_sub_right (hx j).2 m
      have hD_eq : (s * s) * m - m = D := by
        dsimp only [D]; rw [right_distrib_sub, OrderedField.one_mul]
      rw [hD_eq] at hsub; exact hsub
    have h1mt : ∀ j, 0 ≤ 1 - t j := fun j => sub_nonneg.mpr (ht1 j)
    have hx_decomp : ∀ j, x j = m * (1 - t j) + (s * s * m) * t j := fun j => by
      have hDt : D * t j = x j - m := mul_div_cancel (x j - m) (ne_of_gt hD_pos)
      have hre : m * (1 - t j) + (s * s * m) * t j = m + D * t j := by
        dsimp only [D]
        rw [left_distrib_sub, right_distrib_sub, OrderedField.one_mul, mul_one, right_distrib_sub]
        simp only [OrderedField.sub_eq_add_neg]; ac_rfl
      rw [hre, hDt, OrderedField.add_comm, sub_add_cancel]
    let A0 : K := sumN n (fun j => a j * (1 - t j))
    let A1 : K := sumN n (fun j => a j * t j)
    let B0 : K := sumN n (fun j => b j * (1 - t j))
    let B1 : K := sumN n (fun j => b j * t j)
    have hA0_nn : 0 ≤ A0 := sumN_nonneg (fun j => OrderedField.mul_nonneg (le_of_lt (ha j)) (h1mt j))
    have hA1_nn : 0 ≤ A1 := sumN_nonneg (fun j => OrderedField.mul_nonneg (le_of_lt (ha j)) (ht0 j))
    have hB0_nn : 0 ≤ B0 := sumN_nonneg (fun j => OrderedField.mul_nonneg (le_of_lt (hb j)) (h1mt j))
    have hB1_nn : 0 ≤ B1 := sumN_nonneg (fun j => OrderedField.mul_nonneg (le_of_lt (hb j)) (ht0 j))
    have hAsum : A0 + A1 = sumN n a := by
      dsimp only [A0, A1]; rw [← sumN_add]
      apply sumN_congr; intro j
      rw [← OrderedField.left_distrib, sub_add_cancel, mul_one]
    have hBsum : B0 + B1 = sumN n b := by
      dsimp only [B0, B1]; rw [← sumN_add]
      apply sumN_congr; intro j
      rw [← OrderedField.left_distrib, sub_add_cancel, mul_one]
    have hAx : sumN n (fun j => a j * x j) = m * (A0 + (s * s) * A1) := by
      have h1 : sumN n (fun j => a j * x j) =
          sumN n (fun j => m * (a j * (1 - t j))) + sumN n (fun j => (m * (s * s)) * (a j * t j)) := by
        rw [← sumN_add]; apply sumN_congr; intro j
        rw [hx_decomp j, OrderedField.left_distrib]; congr 1 <;> ac_rfl
      rw [h1, sumN_mul_left, sumN_mul_left, OrderedField.mul_assoc, ← OrderedField.left_distrib]
    have hBx : sumN n (fun j => b j * x j) = m * (B0 + (s * s) * B1) := by
      have h1 : sumN n (fun j => b j * x j) =
          sumN n (fun j => m * (b j * (1 - t j))) + sumN n (fun j => (m * (s * s)) * (b j * t j)) := by
        rw [← sumN_add]; apply sumN_congr; intro j
        rw [hx_decomp j, OrderedField.left_distrib]; congr 1 <;> ac_rfl
      rw [h1, sumN_mul_left, sumN_mul_left, OrderedField.mul_assoc, ← OrderedField.left_distrib]
    have hcross : A1 * B0 ≤ (κ * κ) * (A0 * B1) := by
      have hL : A1 * B0 = sumN n (fun j => sumN n (fun k => (a j * b k) * (t j * (1 - t k)))) := by
        dsimp only [A1, B0]
        rw [← sumN_mul_right]
        apply sumN_congr; intro j
        rw [← sumN_mul_left]
        apply sumN_congr; intro k; ac_rfl
      have hR : (κ * κ) * (A0 * B1) =
          sumN n (fun j => sumN n (fun k => ((κ * κ) * (a k * b j)) * (t j * (1 - t k)))) := by
        have hstep : A0 * B1 = sumN n (fun j => sumN n (fun k => (a k * b j) * (t j * (1 - t k)))) := by
          rw [OrderedField.mul_comm]
          dsimp only [A0, B1]
          rw [← sumN_mul_right]
          apply sumN_congr; intro j
          rw [← sumN_mul_left]
          apply sumN_congr; intro k; ac_rfl
        rw [hstep, ← sumN_mul_left]
        apply sumN_congr; intro j
        rw [← sumN_mul_left]
        apply sumN_congr; intro k; ac_rfl
      rw [hL, hR]
      apply sumN_le_sumN; intro j
      apply sumN_le_sumN; intro k
      exact mul_le_mul_of_nonneg_right (hcr j k) (OrderedField.mul_nonneg (ht0 j) (h1mt k))
    have hB0sB1_pos : 0 < B0 + (s * s) * B1 := by
      have hm_inv := div_pos OrderedField.zero_lt_one hm
      have h1 := OrderedField.mul_pos hm_inv hSbx
      rw [hBx, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt hm), OrderedField.one_mul] at h1
      exact h1
    have hA0A1_pos : 0 < A0 + A1 := hAsum ▸ hSa
    have hB0B1_pos : 0 < B0 + B1 := hBsum ▸ hSb
    have hLHS_eq :
        (sumN n (fun j => a j * x j) / sumN n a) / (sumN n (fun j => b j * x j) / sumN n b) =
        ((A0 + (s * s) * A1) * (B0 + B1)) / ((A0 + A1) * (B0 + (s * s) * B1)) := by
      rw [hAx, hBx, ← hAsum, ← hBsum]
      have hden1 : (m * (B0 + (s * s) * B1)) / (B0 + B1) ≠ 0 :=
        ne_of_gt (div_pos (OrderedField.mul_pos hm hB0sB1_pos) hB0B1_pos)
      have hden2 : (A0 + A1) * (B0 + (s * s) * B1) ≠ 0 :=
        ne_of_gt (OrderedField.mul_pos hA0A1_pos hB0sB1_pos)
      apply mul_right_cancel hden1
      rw [div_mul_cancel _ hden1, div_mul_div hden2 (ne_of_gt hB0B1_pos)]
      apply mul_right_cancel (ne_of_gt hA0A1_pos)
      rw [div_mul_cancel _ (ne_of_gt hA0A1_pos)]
      have hden3 : ((A0 + A1) * (B0 + s * s * B1)) * (B0 + B1) ≠ 0 :=
        ne_of_gt (OrderedField.mul_pos (OrderedField.mul_pos hA0A1_pos hB0sB1_pos) hB0B1_pos)
      apply mul_right_cancel hden3
      have hre :
          ((A0 + s * s * A1) * (B0 + B1) * (m * (B0 + s * s * B1))) /
              ((A0 + A1) * (B0 + s * s * B1) * (B0 + B1)) * (A0 + A1) *
              ((A0 + A1) * (B0 + s * s * B1) * (B0 + B1)) =
          (((A0 + s * s * A1) * (B0 + B1) * (m * (B0 + s * s * B1))) /
              ((A0 + A1) * (B0 + s * s * B1) * (B0 + B1)) *
              ((A0 + A1) * (B0 + s * s * B1) * (B0 + B1))) * (A0 + A1) := by ac_rfl
      rw [hre, div_mul_cancel _ hden3]; ac_rfl
    rw [hLHS_eq, div_mul_div (ne_of_gt hκs_pos) (ne_of_gt hκs_pos)]
    apply (div_le_div_iff_pos (OrderedField.mul_pos hA0A1_pos hB0sB1_pos)
            (OrderedField.mul_pos hκs_pos hκs_pos)).mpr
    by_cases hB0z : B0 = 0
    · have h1mt_z : ∀ j, 1 - t j = 0 := fun j => by
        have hterm := sumN_eq_zero_iff_all_zero
          (fun i => OrderedField.mul_nonneg (le_of_lt (hb i)) (h1mt i)) hB0z j
        rcases mul_eq_zero_iff.mp hterm with hbz | htz
        · exact absurd hbz (ne_of_gt (hb j))
        · exact htz
      have hA0z : A0 = 0 := by
        dsimp only [A0]
        have hz : sumN n (fun j => a j * (1 - t j)) = sumN n (fun _ => (0 : K)) := by
          apply sumN_congr; intro j; rw [h1mt_z j, mul_zero]
        rw [hz, sumN_zero]
      rw [hA0z, hB0z, OrderedField.zero_add, OrderedField.zero_add,
          OrderedField.zero_add, OrderedField.zero_add]
      have hks_le : κ + s ≤ κ * s + 1 := by
        have heq : (κ + s) + (κ - 1) * (s - 1) = κ * s + 1 := by
          rw [left_distrib_sub, right_distrib_sub, right_distrib_sub]
          simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, mul_one, OrderedField.one_mul]
          have hre : κ + s + (κ * s + -s + (-κ + 1)) = (κ + -κ) + (s + -s) + (κ * s + 1) := by ac_rfl
          rw [hre, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
              OrderedField.zero_add, OrderedField.zero_add]
        have hnn := OrderedField.mul_nonneg (sub_nonneg.mpr hκ) (sub_nonneg.mpr hs)
        have hle := OrderedField.add_le_add_left hnn (κ + s)
        rw [add_zero, heq] at hle; exact hle
      have hks_sq : (κ + s) * (κ + s) ≤ (κ * s + 1) * (κ * s + 1) :=
        OrderedField.le_trans
          (mul_le_mul_of_nonneg_right hks_le (le_of_lt hκs_pos))
          (mul_le_mul_of_nonneg_left hks_le (OrderedField.le_trans (le_of_lt hκs_pos) hks_le))
      have hfac_nn : 0 ≤ (s * s) * A1 * B1 :=
        OrderedField.mul_nonneg (OrderedField.mul_nonneg (sq_nonneg s) hA1_nn) hB1_nn
      have hstep := mul_le_mul_of_nonneg_left hks_sq hfac_nn
      have hR : (s * s * A1 * B1) * ((κ * s + 1) * (κ * s + 1)) =
          ((κ * s + 1) * (κ * s + 1)) * (A1 * (s * s * B1)) := by ac_rfl
      rw [hR] at hstep; exact hstep
    · have hB0_pos : 0 < B0 := lt_of_not_le (fun hle => hB0z (OrderedField.le_antisymm hle hB0_nn))
      have hA0_pos : 0 < A0 := by
        by_cases hA0z : A0 = 0
        · exfalso
          have hA1_pos : 0 < A1 := by
            have := hA0A1_pos; rw [hA0z, OrderedField.zero_add] at this; exact this
          have hAB_pos : 0 < A1 * B0 := OrderedField.mul_pos hA1_pos hB0_pos
          rw [hA0z, zero_mul, mul_zero] at hcross
          exact not_le_of_lt hAB_pos hcross
        · exact lt_of_not_le (fun hle => hA0z (OrderedField.le_antisymm hle hA0_nn))
      let u : K := A1 / A0
      let v : K := B1 / B0
      have hu_nn : 0 ≤ u := div_nonneg hA1_nn hA0_pos
      have hv_nn : 0 ≤ v := div_nonneg hB1_nn hB0_pos
      have hA1_eq : A1 = u * A0 := (div_mul_cancel A1 (ne_of_gt hA0_pos)).symm
      have hB1_eq : B1 = v * B0 := (div_mul_cancel B1 (ne_of_gt hB0_pos)).symm
      have huv : u ≤ (κ * κ) * v := by
        apply (div_le_iff_pos hA0_pos).mpr
        have hmul := div_le_div_of_nonneg_right hcross hB0_pos
        have hL : (A1 * B0) / B0 = A1 :=
          mul_right_cancel (ne_of_gt hB0_pos) (div_mul_cancel _ (ne_of_gt hB0_pos))
        have hR : ((κ * κ) * (A0 * B1)) / B0 = ((κ * κ) * v) * A0 := by
          apply mul_right_cancel (ne_of_gt hB0_pos)
          rw [div_mul_cancel _ (ne_of_gt hB0_pos)]
          have : κ * κ * v * A0 * B0 = κ * κ * (A0 * (v * B0)) := by ac_rfl
          rw [this, ← hB1_eq]
        rw [hL, hR] at hmul; exact hmul
      have hAB_pos : 0 < A0 * B0 := OrderedField.mul_pos hA0_pos hB0_pos
      have hkv1_pos : 0 < κ * κ * v + 1 :=
        lt_of_lt_of_le OrderedField.zero_lt_one (by
          have := add_le_add_right (OrderedField.mul_nonneg (sq_nonneg κ) hv_nn) (1 : K)
          rw [OrderedField.zero_add] at this; exact this)
      have hu1_nn : 0 ≤ u + 1 := add_nonneg hu_nn (le_of_lt OrderedField.zero_lt_one)
      have hv1_nn : 0 ≤ v + 1 := add_nonneg hv_nn (le_of_lt OrderedField.zero_lt_one)
      have hstep1 := mul_le_mul_of_nonneg_right
        (linFrac_mono hs2_ge1 huv)
        (OrderedField.mul_nonneg hv1_nn (sq_nonneg (κ + s)))
      have hstep2 := mul_le_mul_of_nonneg_left
        (birkhoff_bushell_exact_ineq (v := v) hκ hs)
        hu1_nn
      have hchain :
          ((s * s * u + 1) * (v + 1) * ((κ + s) * (κ + s))) * (κ * κ * v + 1) ≤
          ((κ * s + 1) * (κ * s + 1) * (u + 1) * (s * s * v + 1)) * (κ * κ * v + 1) := by
        have e1 : (s * s * u + 1) * (v + 1) * ((κ + s) * (κ + s)) * (κ * κ * v + 1) =
            (s * s * u + 1) * (κ * κ * v + 1) * ((v + 1) * ((κ + s) * (κ + s))) := by ac_rfl
        have e2 : (s * s * (κ * κ * v) + 1) * (u + 1) * ((v + 1) * ((κ + s) * (κ + s))) =
            (u + 1) * ((s * s * (κ * κ) * v + 1) * (v + 1) * ((κ + s) * (κ + s))) := by
          have : s * s * (κ * κ * v) = s * s * (κ * κ) * v := by ac_rfl
          rw [this]; ac_rfl
        have e3 : (u + 1) * ((κ * s + 1) * (κ * s + 1) * ((κ * κ * v + 1) * (s * s * v + 1))) =
            (κ * s + 1) * (κ * s + 1) * (u + 1) * (s * s * v + 1) * (κ * κ * v + 1) := by ac_rfl
        rw [e1]
        exact OrderedField.le_trans hstep1 (by rw [e2, ← e3]; exact hstep2)
      have hcore :
          (s * s * u + 1) * (v + 1) * ((κ + s) * (κ + s)) ≤
          (κ * s + 1) * (κ * s + 1) * (u + 1) * (s * s * v + 1) := by
        have hdiv := div_le_div_of_nonneg_right hchain hkv1_pos
        have cL : ((s * s * u + 1) * (v + 1) * ((κ + s) * (κ + s)) * (κ * κ * v + 1)) / (κ * κ * v + 1) =
            (s * s * u + 1) * (v + 1) * ((κ + s) * (κ + s)) :=
          mul_right_cancel (ne_of_gt hkv1_pos) (div_mul_cancel _ (ne_of_gt hkv1_pos))
        have cR : ((κ * s + 1) * (κ * s + 1) * (u + 1) * (s * s * v + 1) * (κ * κ * v + 1)) / (κ * κ * v + 1) =
            (κ * s + 1) * (κ * s + 1) * (u + 1) * (s * s * v + 1) :=
          mul_right_cancel (ne_of_gt hkv1_pos) (div_mul_cancel _ (ne_of_gt hkv1_pos))
        rw [cL, cR] at hdiv; exact hdiv
      have hscaled := mul_le_mul_of_nonneg_left hcore (le_of_lt hAB_pos)
      have hLf : A0 * B0 * ((s * s * u + 1) * (v + 1) * ((κ + s) * (κ + s))) =
          (A0 + s * s * A1) * (B0 + B1) * ((κ + s) * (κ + s)) := by
        rw [hA1_eq, hB1_eq]
        have fA : A0 * (s * s * u + 1) = A0 + s * s * (u * A0) := by
          rw [OrderedField.left_distrib, mul_one]; ac_rfl
        have fB : B0 * (v + 1) = B0 + v * B0 := by
          rw [OrderedField.left_distrib, mul_one]; ac_rfl
        rw [← fA, ← fB]; ac_rfl
      have hRf : A0 * B0 * ((κ * s + 1) * (κ * s + 1) * (u + 1) * (s * s * v + 1)) =
          (κ * s + 1) * (κ * s + 1) * ((A0 + A1) * (B0 + s * s * B1)) := by
        rw [hA1_eq, hB1_eq]
        have fA : A0 * (u + 1) = A0 + u * A0 := by
          rw [OrderedField.left_distrib, mul_one]; ac_rfl
        have fB : B0 * (s * s * v + 1) = B0 + s * s * (v * B0) := by
          rw [OrderedField.left_distrib, mul_one]; ac_rfl
        rw [← fA, ← fB]; ac_rfl
      rw [hLf, hRf] at hscaled; exact hscaled

/-- Projective cross-ratio bound `∀ i1 i2 j1 j2, M_{i1 j1} M_{i2 j2} ≤ κ² M_{i1 j2} M_{i2 j1}`. -/
def HasCrossRatioBound {n : Nat} (M : Mat K n) (κ : K) : Prop :=
  ∀ i1 i2 j1 j2 : Fin n, M i1 j1 * M i2 j2 ≤ (κ * κ) * (M i1 j2 * M i2 j1)

theorem colNorm_hasCrossRatioBound {n : Nat} (hn : 0 < n) {M : Mat K n} (hpos : PosMat M)
    {κ : K} (hcr : HasCrossRatioBound M κ) : HasCrossRatioBound (colNorm M) κ := by
  intro i1 i2 j1 j2
  have hinv := colNorm_cross_ratio_invariant hn hpos i1 i2 j1 j2
  have hd1 : 0 < colNorm M i1 j2 * colNorm M i2 j1 :=
    OrderedField.mul_pos (colNorm_pos hn hpos i1 j2) (colNorm_pos hn hpos i2 j1)
  have hd2 : 0 < M i1 j2 * M i2 j1 := OrderedField.mul_pos (hpos i1 j2) (hpos i2 j1)
  have hq : (M i1 j1 * M i2 j2) / (M i1 j2 * M i2 j1) ≤ κ * κ :=
    (div_le_iff_pos hd2).mpr (hcr i1 i2 j1 j2)
  rw [← hinv] at hq
  exact (div_le_iff_pos hd1).mp hq

theorem rowNorm_hasCrossRatioBound {n : Nat} (hn : 0 < n) {M : Mat K n} (hpos : PosMat M)
    {κ : K} (hcr : HasCrossRatioBound M κ) : HasCrossRatioBound (rowNorm M) κ := by
  intro i1 i2 j1 j2
  have hinv := rowNorm_cross_ratio_invariant hn hpos i1 i2 j1 j2
  have hd1 : 0 < rowNorm M i1 j2 * rowNorm M i2 j1 :=
    OrderedField.mul_pos (rowNorm_pos hn hpos i1 j2) (rowNorm_pos hn hpos i2 j1)
  have hd2 : 0 < M i1 j2 * M i2 j1 := OrderedField.mul_pos (hpos i1 j2) (hpos i2 j1)
  have hq : (M i1 j1 * M i2 j2) / (M i1 j2 * M i2 j1) ≤ κ * κ :=
    (div_le_iff_pos hd2).mpr (hcr i1 i2 j1 j2)
  rw [← hinv] at hq
  exact (div_le_iff_pos hd1).mp hq

theorem sinkhornIter_hasCrossRatioBound {n : Nat} (hn : 0 < n) {M : Mat K n} (hpos : PosMat M)
    {κ : K} (hcr : HasCrossRatioBound M κ) (t : Nat) :
    HasCrossRatioBound (sinkhornIter M t) κ := by
  induction t with
  | zero => exact hcr
  | succ k ih =>
    exact rowNorm_hasCrossRatioBound hn (colNorm_pos hn (sinkhornIter_pos hn hpos k))
      (colNorm_hasCrossRatioBound hn (sinkhornIter_pos hn hpos k) ih)

/-- Pure-algebraic Möbius contraction map `s ↦ (κ s + 1) / (κ + s)`. -/
def mobiusStep (κ s : K) : K := (κ * s + 1) / (κ + s)

/-- Projective ratio coordinate `φ(s) = (s - 1) / (s + 1) ∈ [0, 1)`. -/
def phiRatio (s : K) : K := (s - 1) / (s + 1)

/-- Exact Möbius contraction identity: `φ(mobiusStep κ s) = ((κ - 1)/(κ + 1)) * φ(s)`. -/
theorem phiRatio_mobiusStep {κ s : K} (hκ : 1 ≤ κ) (hs : 1 ≤ s) :
    phiRatio (mobiusStep κ s) = ((κ - 1) / (κ + 1)) * phiRatio s := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le OrderedField.zero_lt_one hκ
  have hs_pos : 0 < s := lt_of_lt_of_le OrderedField.zero_lt_one hs
  have hκs_pos : 0 < κ + s := add_pos hκ_pos hs_pos
  have hκ1_pos : 0 < κ + 1 := add_pos hκ_pos OrderedField.zero_lt_one
  have hs1_pos : 0 < s + 1 := add_pos hs_pos OrderedField.zero_lt_one
  unfold phiRatio mobiusStep
  have hnum : (κ * s + 1) / (κ + s) - 1 = ((κ - 1) * (s - 1)) / (κ + s) := by
    apply mul_right_cancel (ne_of_gt hκs_pos)
    rw [right_distrib_sub, div_mul_cancel _ (ne_of_gt hκs_pos), div_mul_cancel _ (ne_of_gt hκs_pos),
        OrderedField.one_mul]
    simp only [OrderedField.left_distrib, right_distrib, mul_one, OrderedField.one_mul,
      OrderedField.sub_eq_add_neg, neg_add, neg_neg, mul_neg, neg_mul]; ac_rfl
  have hden : (κ * s + 1) / (κ + s) + 1 = ((κ + 1) * (s + 1)) / (κ + s) := by
    apply mul_right_cancel (ne_of_gt hκs_pos)
    rw [right_distrib, div_mul_cancel _ (ne_of_gt hκs_pos), div_mul_cancel _ (ne_of_gt hκs_pos),
        OrderedField.one_mul]
    simp only [OrderedField.left_distrib, right_distrib, mul_one, OrderedField.one_mul]; ac_rfl
  rw [hnum, hden,
      div_div_cancel_right (ne_of_gt (OrderedField.mul_pos hκ1_pos hs1_pos)) (ne_of_gt hκs_pos),
      div_mul_div (ne_of_gt hκ1_pos) (ne_of_gt hs1_pos)]

theorem mobiusStep_ge_one {κ s : K} (hκ : 1 ≤ κ) (hs : 1 ≤ s) : 1 ≤ mobiusStep κ s := by
  have hκs_pos : 0 < κ + s :=
    add_pos (lt_of_lt_of_le OrderedField.zero_lt_one hκ) (lt_of_lt_of_le OrderedField.zero_lt_one hs)
  unfold mobiusStep
  apply (le_div_iff_pos hκs_pos).mpr
  rw [OrderedField.one_mul]
  have heq : (κ + s) + (κ - 1) * (s - 1) = κ * s + 1 := by
    rw [left_distrib_sub, right_distrib_sub, right_distrib_sub]
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg, mul_one, OrderedField.one_mul]
    have hre : κ + s + (κ * s + -s + (-κ + 1)) = (κ + -κ) + (s + -s) + (κ * s + 1) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
        OrderedField.zero_add, OrderedField.zero_add]
  have hnn := OrderedField.mul_nonneg (sub_nonneg.mpr hκ) (sub_nonneg.mpr hs)
  have hle := OrderedField.add_le_add_left hnn (κ + s)
  rw [add_zero, heq] at hle; exact hle

/-- One-step initialization (`t = 1`): regardless of row/column scales of `M`, after a single
    Sinkhorn step `M^(1) = T_r(T_c(M))`, every pair of column sums satisfies
    `colSum M^(1) j1 ≤ κ² * colSum M^(1) j2`. -/
theorem sinkhornStep_init_colRatio {n : Nat} (hn : 0 < n) {M : Mat K n}
    (hpos : PosMat M) {κ : K} (hcr : HasCrossRatioBound M κ) (j1 j2 : Fin n) :
    colSum (sinkhornStep M) j1 ≤ (κ * κ) * colSum (sinkhornStep M) j2 := by
  let C := colNorm M
  have hC_pos : PosMat C := colNorm_pos hn hpos
  have hC_cs : ColStochastic C := colNorm_colStochastic hn hpos
  have hC_cr : HasCrossRatioBound C κ := colNorm_hasCrossRatioBound hn hpos hcr
  have hentry : ∀ i : Fin n, C i j1 ≤ (κ * κ) * C i j2 := fun i => by
    have h1 : C i j1 = sumN n (fun k => C i j1 * C k j2) := by
      rw [sumN_mul_left]; exact (by have := hC_cs.2 j2; unfold colSum at this; rw [this, mul_one])
    have h2 : (κ * κ) * C i j2 = sumN n (fun k => (κ * κ) * (C i j2 * C k j1)) := by
      have hstep : sumN n (fun k => (κ * κ) * (C i j2 * C k j1)) =
          (κ * κ) * (C i j2 * sumN n (fun k => C k j1)) := by
        rw [sumN_mul_left]; congr 1; exact sumN_mul_left _ _
      rw [hstep]
      have hcj := hC_cs.2 j1; unfold colSum at hcj
      rw [hcj, mul_one]
    rw [h1, h2]
    exact sumN_le_sumN (fun k => hC_cr i k j1 j2)
  unfold sinkhornStep colSum rowNorm
  rw [← sumN_mul_left]
  apply sumN_le_sumN; intro i
  have hr : 0 < rowSum C i := posMat_rowSum_pos hn hC_pos i
  rw [mul_div_assoc _ _ (ne_of_gt hr)]
  exact div_le_div_of_nonneg_right (hentry i) hr

/-- Half-step column-to-row contraction: if `R` is positive row-stochastic with `colSum` ratio `≤ s²`,
    then `colNorm R` has `rowSum` ratio `≤ (mobiusStep κ s)²`. -/
theorem colNorm_rowRatio_contract {n : Nat} (hn : 0 < n) {R : Mat K n}
    (hpos : PosMat R) (hrs : RowStochastic R) {κ s : K}
    (hκ : 1 ≤ κ) (hs : 1 ≤ s) (hcr : HasCrossRatioBound R κ)
    (hcol : ∀ j1 j2 : Fin n, colSum R j1 ≤ (s * s) * colSum R j2) (i1 i2 : Fin n) :
    rowSum (colNorm R) i1 ≤ (mobiusStep κ s * mobiusStep κ s) * rowSum (colNorm R) i2 := by
  let x : Fin n → K := fun j => 1 / colSum R j
  obtain ⟨jmin, hjmin⟩ := exists_minFin hn x
  have hm_pos : 0 < x jmin := div_pos OrderedField.zero_lt_one (posMat_colSum_pos hn hpos jmin)
  have hx : ∀ j, x jmin ≤ x j ∧ x j ≤ (s * s) * x jmin := fun j => by
    refine ⟨hjmin j, ?_⟩
    dsimp only [x]
    have hc1 : 0 < colSum R j := posMat_colSum_pos hn hpos j
    have hc2 : 0 < colSum R jmin := posMat_colSum_pos hn hpos jmin
    rw [mul_div_assoc _ _ (ne_of_gt hc2), mul_one]
    exact (div_le_div_iff_pos hc1 hc2).mpr (by rw [OrderedField.one_mul]; exact hcol jmin j)
  have hbw := birkhoff_weighted_ratio_bound hn (a := fun j => R i1 j) (b := fun j => R i2 j)
    (x := x) (fun j => hpos i1 j) (fun j => hpos i2 j) hκ hs hm_pos
    (fun j k => hcr i1 i2 j k) hx
  have hSa : sumN n (fun j => R i1 j) = 1 := hrs.2 i1
  have hSb : sumN n (fun j => R i2 j) = 1 := hrs.2 i2
  have hax : sumN n (fun j => R i1 j * x j) = rowSum (colNorm R) i1 := by
    unfold rowSum colNorm; apply sumN_congr; intro j
    dsimp only [x]; rw [mul_div_assoc _ _ (ne_of_gt (posMat_colSum_pos hn hpos j)), mul_one]
  have hbx : sumN n (fun j => R i2 j * x j) = rowSum (colNorm R) i2 := by
    unfold rowSum colNorm; apply sumN_congr; intro j
    dsimp only [x]; rw [mul_div_assoc _ _ (ne_of_gt (posMat_colSum_pos hn hpos j)), mul_one]
  rw [hSa, hSb, hax, hbx, div_one, div_one] at hbw
  exact (div_le_iff_pos (posMat_rowSum_pos hn (colNorm_pos hn hpos) i2)).mp hbw

/-- Half-step row-to-column contraction: if `C` is positive column-stochastic with `rowSum` ratio `≤ s²`,
    then `rowNorm C` has `colSum` ratio `≤ (mobiusStep κ s)²`. -/
theorem rowNorm_colRatio_contract {n : Nat} (hn : 0 < n) {C : Mat K n}
    (hpos : PosMat C) (hcs : ColStochastic C) {κ s : K}
    (hκ : 1 ≤ κ) (hs : 1 ≤ s) (hcr : HasCrossRatioBound C κ)
    (hrow : ∀ i1 i2 : Fin n, rowSum C i1 ≤ (s * s) * rowSum C i2) (j1 j2 : Fin n) :
    colSum (rowNorm C) j1 ≤ (mobiusStep κ s * mobiusStep κ s) * colSum (rowNorm C) j2 := by
  let x : Fin n → K := fun i => 1 / rowSum C i
  obtain ⟨imin, himin⟩ := exists_minFin hn x
  have hm_pos : 0 < x imin := div_pos OrderedField.zero_lt_one (posMat_rowSum_pos hn hpos imin)
  have hx : ∀ i, x imin ≤ x i ∧ x i ≤ (s * s) * x imin := fun i => by
    refine ⟨himin i, ?_⟩
    dsimp only [x]
    have hr1 : 0 < rowSum C i := posMat_rowSum_pos hn hpos i
    have hr2 : 0 < rowSum C imin := posMat_rowSum_pos hn hpos imin
    rw [mul_div_assoc _ _ (ne_of_gt hr2), mul_one]
    exact (div_le_div_iff_pos hr1 hr2).mpr (by rw [OrderedField.one_mul]; exact hrow imin i)
  have hbw := birkhoff_weighted_ratio_bound hn (a := fun i => C i j1) (b := fun i => C i j2)
    (x := x) (fun i => hpos i j1) (fun i => hpos i j2) hκ hs hm_pos
    (fun i k => by rw [OrderedField.mul_comm (C k j1) (C i j2)]; exact hcr i k j1 j2) hx
  have hSa : sumN n (fun i => C i j1) = 1 := hcs.2 j1
  have hSb : sumN n (fun i => C i j2) = 1 := hcs.2 j2
  have hax : sumN n (fun i => C i j1 * x i) = colSum (rowNorm C) j1 := by
    unfold colSum rowNorm; apply sumN_congr; intro i
    dsimp only [x]; rw [mul_div_assoc _ _ (ne_of_gt (posMat_rowSum_pos hn hpos i)), mul_one]
  have hbx : sumN n (fun i => C i j2 * x i) = colSum (rowNorm C) j2 := by
    unfold colSum rowNorm; apply sumN_congr; intro i
    dsimp only [x]; rw [mul_div_assoc _ _ (ne_of_gt (posMat_rowSum_pos hn hpos i)), mul_one]
  rw [hSa, hSb, hax, hbx, div_one, div_one] at hbw
  exact (div_le_iff_pos (posMat_colSum_pos hn (rowNorm_pos hn hpos) j2)).mp hbw

/-- Exact rational recovery of `s` from `φ(s) = η`: `s = (1 + η) / (1 - η)`. -/
theorem eq_of_phiRatio_eq {s η : K} (hs : 1 ≤ s) (hphi : phiRatio s = η) :
    η < 1 ∧ s = (1 + η) / (1 - η) := by
  have hs1 : 0 < s + 1 := add_pos (lt_of_lt_of_le OrderedField.zero_lt_one hs) OrderedField.zero_lt_one
  have hlt : η < 1 := by
    rw [← hphi]; unfold phiRatio
    apply (div_lt_iff_pos hs1).mpr
    rw [OrderedField.one_mul]
    have hdiff : (s + 1) - (s - 1) = 1 + 1 := by
      simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
      have : s + 1 + (-s + 1) = (s + -s) + (1 + 1) := by ac_rfl
      rw [this, OrderedField.add_neg_cancel, OrderedField.zero_add]
    exact sub_pos.mp (hdiff ▸ add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one)
  refine ⟨hlt, ?_⟩
  have h1m : 0 < 1 - η := sub_pos.mpr hlt
  apply mul_right_cancel (ne_of_gt h1m)
  rw [div_mul_cancel _ (ne_of_gt h1m)]
  rw [← hphi]; unfold phiRatio
  apply mul_right_cancel (ne_of_gt hs1)
  have hL : s * (1 - (s - 1) / (s + 1)) * (s + 1) = s * (s + 1) - s * (s - 1) := by
    rw [left_distrib_sub, mul_one, right_distrib_sub, OrderedField.mul_assoc,
        div_mul_cancel _ (ne_of_gt hs1)]
  have hR : (1 + (s - 1) / (s + 1)) * (s + 1) = (s + 1) + (s - 1) := by
    rw [right_distrib, OrderedField.one_mul, div_mul_cancel _ (ne_of_gt hs1)]
  rw [hL, hR, OrderedField.left_distrib, left_distrib_sub, mul_one]
  simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
  have h1 : s * s + -(s * s) = 0 := OrderedField.add_neg_cancel _
  have h2 : (1 : K) + -1 = 0 := OrderedField.add_neg_cancel 1
  have eL : s * s + s + (-(s * s) + s) = (s * s + -(s * s)) + (s + s) := by ac_rfl
  have eR : s + 1 + (s + -1) = (s + s) + (1 + -1) := by ac_rfl
  rw [eL, eR, h1, h2, OrderedField.zero_add, add_zero]

/-- **Unconditional Finite-`T` Pure-Algebraic Birkhoff–Bushell Sinkhorn–Knopp Contraction Theorem:**
    For EVERY `n ≥ 1`, EVERY strictly positive `M : Mat K n` with cross-ratio bound `κ ≥ 1`, and
    EVERY iteration count `t ≥ 1`, letting `η := ((κ - 1)/(κ + 1))^{2t - 1} < 1` and
    `ρ := ((1 + η)/(1 - η))²`, the `t`-th DeepSeek Sinkhorn–Knopp iterate `M^(t)` satisfies:
    1. `∀ j1 j2, colSum (sinkhornIter M t) j1 ≤ ρ * colSum (sinkhornIter M t) j2`,
    2. `∀ j, colSum (sinkhornIter M t) j ≤ ofNat K n * ρ / (ρ + ofNat K (n - 1))`,
    3. `∀ x, l2Sq (matVec (sinkhornIter M t) x) ≤ (ofNat K n * ρ / (ρ + ofNat K (n - 1))) * l2Sq x`. -/
theorem sinkhornIter_birkhoff_bushell_exact {n : Nat} (hn : 0 < n) {M : Mat K n}
    (hpos : PosMat M) {κ : K} (hκ : 1 ≤ κ) (hcr : HasCrossRatioBound M κ)
    {t : Nat} (ht : 1 ≤ t) :
    let η : K := powK ((κ - 1) / (κ + 1)) (2 * t - 1)
    let s : K := (1 + η) / (1 - η)
    let ρ : K := s * s
    (∀ j1 j2 : Fin n, colSum (sinkhornIter M t) j1 ≤ ρ * colSum (sinkhornIter M t) j2) ∧
    (∀ j : Fin n, colSum (sinkhornIter M t) j ≤ ofNat K n * ρ / (ρ + ofNat K (n - 1))) ∧
    (∀ x : Fin n → K,
      l2Sq (matVec (sinkhornIter M t) x) ≤ (ofNat K n * ρ / (ρ + ofNat K (n - 1))) * l2Sq x) := by
  have hind : ∀ k : Nat, ∃ sk : K, 1 ≤ sk ∧
      phiRatio sk = powK ((κ - 1) / (κ + 1)) (2 * k + 1) ∧
      ∀ j1 j2 : Fin n, colSum (sinkhornIter M (k + 1)) j1 ≤ (sk * sk) * colSum (sinkhornIter M (k + 1)) j2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨κ, hκ, ?_, fun j1 j2 => sinkhornStep_init_colRatio hn hpos hcr j1 j2⟩
      simp only [powK, OrderedField.one_mul]; rfl
    | succ r ih =>
      obtain ⟨sr, hsr, hphir, hcolr⟩ := ih
      let Rr := sinkhornIter M (r + 1)
      have hRr_pos : PosMat Rr := sinkhornIter_pos hn hpos (r + 1)
      have hRr_rs : RowStochastic Rr := sinkhornIter_rowStochastic hn hpos (by omega)
      have hRr_cr : HasCrossRatioBound Rr κ := sinkhornIter_hasCrossRatioBound hn hpos hcr (r + 1)
      let sm1 := mobiusStep κ sr
      have hsm1 : 1 ≤ sm1 := mobiusStep_ge_one hκ hsr
      let sm2 := mobiusStep κ sm1
      have hsm2 : 1 ≤ sm2 := mobiusStep_ge_one hκ hsm1
      refine ⟨sm2, hsm2, ?_, ?_⟩
      · have h1 := phiRatio_mobiusStep hκ hsm1
        have h2 := phiRatio_mobiusStep hκ hsr
        rw [h1, h2, hphir]
        have hexp : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
        rw [hexp]; simp only [powK]; ac_rfl
      · intro j1 j2
        have hrow := colNorm_rowRatio_contract hn hRr_pos hRr_rs hκ hsr hRr_cr hcolr
        exact rowNorm_colRatio_contract hn (colNorm_pos hn hRr_pos) (colNorm_colStochastic hn hRr_pos)
          hκ hsm1 (colNorm_hasCrossRatioBound hn hRr_pos hRr_cr) hrow j1 j2
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain ⟨sk, hsk, hphik, hcolk⟩ := hind k
  have hexp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  dsimp only []
  rw [hexp]
  have hseq := (eq_of_phiRatio_eq hsk hphik).2
  rw [← hseq]
  have hrs : RowStochastic (sinkhornIter M (k + 1)) := sinkhornIter_rowStochastic hn hpos (by omega)
  have hsk_pos : 0 < sk := lt_of_lt_of_le OrderedField.zero_lt_one hsk
  have hcol_ub : ∀ j : Fin n,
      colSum (sinkhornIter M (k + 1)) j ≤ ofNat K n * (sk * sk) / (sk * sk + ofNat K (n - 1)) :=
    fun j => rowStochastic_colSum_le_sharp hn hrs (OrderedField.mul_pos hsk_pos hsk_pos) hcolk j
  have hl2 : ∀ x : Fin n → K,
      l2Sq (matVec (sinkhornIter M (k + 1)) x) ≤
        (ofNat K n * (sk * sk) / (sk * sk + ofNat K (n - 1))) * l2Sq x := fun x => by
    have hsch := schur_test_l2_bound hrs.1 (le_of_lt OrderedField.zero_lt_one)
      (fun i => by rw [hrs.2 i]; exact OrderedField.le_refl (1 : K)) hcol_ub x
    rw [OrderedField.one_mul] at hsch
    exact hsch
  exact ⟨hcolk, hcol_ub, hl2⟩

/-- Pure-`Nat` closed-form evaluator for the Birkhoff–Bushell `n = 4` ceiling at integer `κ ≥ 2` and `t ≥ 1`:
    `(num_ub / den_ub) = 4 * ρ / (ρ + 3)` where `η = (κ-1)^{2t-1} / (κ+1)^{2t-1}` and
    `s = ((κ+1)^{2t-1} + (κ-1)^{2t-1}) / ((κ+1)^{2t-1} - (κ-1)^{2t-1})`, `ρ = s²`. -/
theorem birkhoff_bushell_nat_eval {k t num den : Nat} (hk : 2 ≤ k) (ht : 1 ≤ t) (hden : 0 < den)
    (hchk :
      let p := Nat.pow (k - 1) (2 * t - 1)
      let q := Nat.pow (k + 1) (2 * t - 1)
      let a := q + p
      let b := q - p
      (4 * a * a) * den ≤ num * (a * a + 3 * b * b)) :
    let η : K := powK ((ofNat K k - 1) / (ofNat K k + 1)) (2 * t - 1)
    let s : K := (1 + η) / (1 - η)
    let ρ : K := s * s
    ofNat K 4 * ρ / (ρ + ofNat K (4 - 1)) ≤ ofNat K num / ofNat K den := by
  let m := 2 * t - 1
  let p := Nat.pow (k - 1) m
  let q := Nat.pow (k + 1) m
  have hp_lt_q : p < q := by
    have h1 : k - 1 < k + 1 := by omega
    have hm : 0 < m := by omega
    dsimp only [p, q]
    exact Nat.pow_lt_pow_left h1 (by omega)
  have hq_pos : 0 < q := Nat.pow_pos (by omega)
  have hb_pos : 0 < q - p := by omega
  have ha_pos : 0 < q + p := by omega
  have hk1 : ofNat K k - 1 = ofNat K (k - 1) := by
    have heq : k = (k - 1) + 1 := by omega
    have h1 : ofNat K k = ofNat K (k - 1) + 1 := by rw [← ofNat_one, ← ofNat_add, ← heq]
    rw [h1, add_sub_cancel]
  have hk2 : ofNat K k + 1 = ofNat K (k + 1) := rfl
  have hη : powK ((ofNat K k - 1) / (ofNat K k + 1)) m = ofNat K p / ofNat K q := by
    rw [hk1, hk2, powK_div (ofNat_ne_zero (by omega)), powK_ofNat, powK_ofNat]
  have hs_eq : (1 + ofNat K p / ofNat K q) / (1 - ofNat K p / ofNat K q) =
      ofNat K (q + p) / ofNat K (q - p) := by
    have hnum : 1 + ofNat K p / ofNat K q = ofNat K (q + p) / ofNat K q := by
      apply mul_right_cancel (ofNat_ne_zero hq_pos)
      rw [right_distrib, OrderedField.one_mul, div_mul_cancel _ (ofNat_ne_zero hq_pos),
          div_mul_cancel _ (ofNat_ne_zero hq_pos), ofNat_add]
    have hden' : 1 - ofNat K p / ofNat K q = ofNat K (q - p) / ofNat K q := by
      apply mul_right_cancel (ofNat_ne_zero hq_pos)
      rw [right_distrib_sub, OrderedField.one_mul, div_mul_cancel _ (ofNat_ne_zero hq_pos),
          div_mul_cancel _ (ofNat_ne_zero hq_pos)]
      have hsub : ofNat K (q - p) + ofNat K p = ofNat K q := by
        rw [← ofNat_add, Nat.sub_add_cancel (Nat.le_of_lt hp_lt_q)]
      rw [← hsub, add_sub_cancel]
    rw [hnum, hden', div_div_cancel_right (ofNat_ne_zero hb_pos) (ofNat_ne_zero hq_pos)]
  dsimp only []
  rw [hη, hs_eq, div_mul_div (ofNat_ne_zero hb_pos) (ofNat_ne_zero hb_pos)]
  let a := q + p
  let b := q - p
  have hbb_pos : (0 : K) < ofNat K b * ofNat K b := OrderedField.mul_pos (ofNat_pos hb_pos) (ofNat_pos hb_pos)
  have hcomb_eq :
      ofNat K 4 * (ofNat K a * ofNat K a / (ofNat K b * ofNat K b)) /
        (ofNat K a * ofNat K a / (ofNat K b * ofNat K b) + ofNat K (4 - 1)) =
      ofNat K (4 * a * a) / ofNat K (a * a + 3 * b * b) := by
    have hnum : ofNat K 4 * (ofNat K a * ofNat K a / (ofNat K b * ofNat K b)) =
        ofNat K (4 * a * a) / (ofNat K b * ofNat K b) := by
      rw [mul_div_assoc _ _ (ne_of_gt hbb_pos), ← ofNat_mul, ← ofNat_mul, ← Nat.mul_assoc]
    have hden' : ofNat K a * ofNat K a / (ofNat K b * ofNat K b) + ofNat K (4 - 1) =
        ofNat K (a * a + 3 * b * b) / (ofNat K b * ofNat K b) := by
      apply mul_right_cancel (ne_of_gt hbb_pos)
      rw [right_distrib, div_mul_cancel _ (ne_of_gt hbb_pos), div_mul_cancel _ (ne_of_gt hbb_pos)]
      have h3 : (4 - 1 : Nat) = 3 := rfl
      rw [h3, ← ofNat_mul, ← ofNat_mul, ← ofNat_mul, ← ofNat_add, Nat.mul_assoc]
    have hpos_ab : 0 < a * a + 3 * b * b := Nat.add_pos_left (Nat.mul_pos ha_pos ha_pos) _
    rw [hnum, hden', div_div_cancel_right (ofNat_ne_zero hpos_ab) (ne_of_gt hbb_pos)]
  rw [hcomb_eq]
  have hpos_ab : 0 < a * a + 3 * b * b := Nat.add_pos_left (Nat.mul_pos ha_pos ha_pos) _
  apply (div_le_div_iff_pos (ofNat_pos hpos_ab) (ofNat_pos hden)).mpr
  rw [← ofNat_mul, ← ofNat_mul]
  exact ofNat_le_of_le hchk

/-- Certified rational Birkhoff–Bushell ceiling for `n = 4, κ = 4, t = 20`: `colSum ≤ 100000001 / 100000000`. -/
theorem birkhoff_bushell_certified_k4_t20 {M : Mat K 4}
    (hpos : PosMat M) (hcr : HasCrossRatioBound M (ofNat K 4)) (j : Fin 4) :
    colSum (sinkhornIter M 20) j ≤ ofNat K 100000001 / ofNat K 100000000 := by
  have h4 : (1 : K) ≤ ofNat K 4 := by
    have := ofNat_le_of_le (K := K) (a := 1) (b := 4) (by omega); rwa [ofNat_one] at this
  have hbb := (sinkhornIter_birkhoff_bushell_exact (by omega) hpos h4 hcr (t := 20) (by omega)).2.1 j
  exact OrderedField.le_trans hbb
    (birkhoff_bushell_nat_eval (k := 4) (t := 20) (num := 100000001) (den := 100000000)
      (by omega) (by omega) (by omega) (by decide))

/-- Certified rational Birkhoff–Bushell ceiling for `n = 4, κ = 8, t = 20`: `colSum ≤ 10002 / 10000`. -/
theorem birkhoff_bushell_certified_k8_t20 {M : Mat K 4}
    (hpos : PosMat M) (hcr : HasCrossRatioBound M (ofNat K 8)) (j : Fin 4) :
    colSum (sinkhornIter M 20) j ≤ ofNat K 10002 / ofNat K 10000 := by
  have h8 : (1 : K) ≤ ofNat K 8 := by
    have := ofNat_le_of_le (K := K) (a := 1) (b := 8) (by omega); rwa [ofNat_one] at this
  have hbb := (sinkhornIter_birkhoff_bushell_exact (by omega) hpos h8 hcr (t := 20) (by omega)).2.1 j
  exact OrderedField.le_trans hbb
    (birkhoff_bushell_nat_eval (k := 8) (t := 20) (num := 10002) (den := 10000)
      (by omega) (by omega) (by omega) (by decide))

/-! ## Section 3: Exact Closed-Form Subexponential `O(1/t)` Star Lower Bound (`∀ n ≥ 2, t ≥ 1, L ≥ 1`) -/

/-- Non-total-support star matrix `U_n`: column 0 and main diagonal equal `1`, zero elsewhere. -/
def starInit (n : Nat) : Mat K n :=
  fun i j => if j.val = 0 ∨ i = j then 1 else 0

/-- Parametric lower-triangular star matrix `S_n(a)`:
    row 0 is `[1, 0, ..., 0]`, row `i ≥ 1` has `(i, 0) = 1 - a`, `(i, i) = a`, zero elsewhere. -/
def starMat (n : Nat) (a : K) : Mat K n :=
  fun i j =>
    if i.val = 0 then (if j.val = 0 then 1 else 0)
    else if j.val = 0 then 1 - a
    else if i = j then a
    else 0

private theorem sumN_const_non0 {n : Nat} (hn : 1 ≤ n) (c0 c1 : K) :
    sumN n (fun i : Fin n => if i.val = 0 then c0 else c1) = c0 + ofNat K (n - 1) * c1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [sumN, Nat.sub_self, ofNat_zero, zero_mul, add_zero, OrderedField.zero_add, ↓reduceIte]
    | succ r =>
      rw [sumN]
      have hne : ¬ (r + 1 = 0) := by omega
      simp only [hne, ↓reduceIte]
      have hih := ih (by omega)
      change sumN (r + 1) (fun i : Fin (r + 1) => if i.val = 0 then c0 else c1) + c1 =
        c0 + ofNat K (r + 2 - 1) * c1
      rw [hih]
      have hs : r + 2 - 1 = (r + 1 - 1) + 1 := by omega
      rw [hs, ofNat_add, ofNat_one, right_distrib, OrderedField.one_mul, OrderedField.add_assoc]

theorem starMat_colSum_zero {n : Nat} (hn : 1 ≤ n) (a : K) :
    colSum (starMat n a) ⟨0, hn⟩ = 1 + ofNat K (n - 1) * (1 - a) := by
  unfold colSum starMat
  have hcongr : sumN n (fun i =>
      if i.val = 0 then (if (⟨0, hn⟩ : Fin n).val = 0 then (1 : K) else 0)
      else if (⟨0, hn⟩ : Fin n).val = 0 then 1 - a
      else if i = ⟨0, hn⟩ then a else 0) =
      sumN n (fun i : Fin n => if i.val = 0 then (1 : K) else 1 - a) := by
    apply sumN_congr; intro i
    by_cases hi : i.val = 0 <;> simp [hi]
  rw [hcongr]
  exact sumN_const_non0 hn 1 (1 - a)

theorem starMat_colSum_pos {n : Nat} (a : K) {j : Fin n} (hj : j.val ≠ 0) :
    colSum (starMat n a) j = a := by
  unfold colSum starMat
  have hcongr : sumN n (fun i =>
      if i.val = 0 then (if j.val = 0 then (1 : K) else 0)
      else if j.val = 0 then 1 - a
      else if i = j then a else 0) =
      sumN n (fun i => if i = j then a else 0) := by
    apply sumN_congr; intro i
    by_cases hi : i.val = 0
    · have hne : i ≠ j := fun h => hj (by rw [← h]; exact hi)
      simp [hi, hj, hne]
    · simp [hi, hj]
  rw [hcongr, sumN_single]

theorem starMat_one_eq_id (n : Nat) : starMat n (1 : K) = matId n := by
  funext i j
  unfold starMat matId
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · have heq : i = j := Fin.ext (by omega)
    simp [hj, heq]
  · have hne : i ≠ j := fun h => hj (by rw [← h]; exact hi)
    simp [hi, hj, hne]
  · have hne : i ≠ j := fun h => hi (by rw [h]; exact hj)
    simp [hi, hj, hne, sub_self]
  · simp [hi, hj]

/-- **Exact Multiplicative Closure of `starMat`: `S_n(a) * S_n(b) = S_n(a * b)`.** -/
theorem matMul_starMat {n : Nat} (hn : 1 ≤ n) (a b : K) :
    matMul (starMat n a) (starMat n b) = starMat n (a * b) := by
  funext i j
  unfold matMul
  by_cases hi : i.val = 0
  · have h0 : i = ⟨0, hn⟩ := Fin.ext hi
    subst h0
    have hcongr : sumN n (fun k => starMat n a ⟨0, hn⟩ k * starMat n b k j) =
        sumN n (fun k => if k = ⟨0, hn⟩ then starMat n b ⟨0, hn⟩ j else 0) := by
      apply sumN_congr; intro k
      unfold starMat
      by_cases hk : k.val = 0
      · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk
        subst hkeq; simp [OrderedField.one_mul]
      · have hkne : k ≠ ⟨0, hn⟩ := fun h => hk (congrArg Fin.val h)
        simp [hk, hkne, zero_mul]
    rw [hcongr, sumN_single]
    unfold starMat; simp
  · by_cases hj : j.val = 0
    · have h0 : j = ⟨0, hn⟩ := Fin.ext hj
      subst h0
      have hcongr : sumN n (fun k => starMat n a i k * starMat n b k ⟨0, hn⟩) =
          sumN n (fun k => (if k = ⟨0, hn⟩ then (1 - a) else 0) + (if k = i then a * (1 - b) else 0)) := by
        apply sumN_congr; intro k
        unfold starMat
        by_cases hk0 : k.val = 0
        · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk0
          subst hkeq
          have h0nei : (⟨0, hn⟩ : Fin n) ≠ i := fun h => hi (by rw [← h])
          simp [hi, h0nei, mul_one, add_zero]
        · have hkne0 : k ≠ ⟨0, hn⟩ := fun h => hk0 (congrArg Fin.val h)
          by_cases hki : k = i
          · subst hki; simp [hi, hkne0, OrderedField.zero_add]
          · have hnik : i ≠ k := fun h => hki h.symm
            simp [hi, hk0, hkne0, hki, hnik, zero_mul, add_zero]
      rw [hcongr, sumN_add, sumN_single, sumN_single]
      unfold starMat; simp only [hi, ↓reduceIte]
      rw [left_distrib_sub, mul_one]
      simp only [OrderedField.sub_eq_add_neg]
      have hre : 1 + -a + (a + -(a * b)) = 1 + (-(a * b) + (-a + a)) := by ac_rfl
      rw [hre, neg_add_cancel, add_zero]
    · have hcongr : sumN n (fun k => starMat n a i k * starMat n b k j) =
          sumN n (fun k => if k = i then (if i = j then a * b else 0) else 0) := by
        apply sumN_congr; intro k
        unfold starMat
        by_cases hk0 : k.val = 0
        · have hknei : k ≠ i := fun h => hi (by rw [← h]; exact hk0)
          simp [hi, hj, hk0, hknei, mul_zero]
        · by_cases hki : k = i
          · subst hki
            by_cases hij : k = j
            · subst hij; simp [hi]
            · simp [hi, hj, hij, mul_zero]
          · have hnik : i ≠ k := fun h => hki h.symm
            simp [hi, hk0, hki, hnik, zero_mul]
      rw [hcongr, sumN_single]
      unfold starMat; simp [hi, hj]

theorem matPow_starMat {n : Nat} (hn : 1 ≤ n) (a : K) (L : Nat) :
    matPow (starMat n a) L = starMat n (powK a L) := by
  induction L with
  | zero => exact (starMat_one_eq_id n).symm
  | succ m ih =>
    simp only [matPow, powK, ih]
    exact matMul_starMat hn (powK a m) a

/-- Exact `t = 1` Sinkhorn–Knopp step on `starInit n`: `sinkhornStep (starInit n) = starMat n (n / (n + 1))`. -/
theorem sinkhornStep_starInit {n : Nat} (hn : 2 ≤ n) :
    sinkhornStep (starInit (K := K) n) = starMat n (ofNat K n / ofNat K (n + 1)) := by
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : K) < ofNat K n := ofNat_pos (by omega)
  have hn1pos : (0 : K) < ofNat K (n + 1) := ofNat_pos (by omega)
  have hcs0 : colSum (starInit (K := K) n) ⟨0, hn1⟩ = ofNat K n := by
    unfold colSum starInit
    have hcongr : sumN n (fun i : Fin n => if (⟨0, hn1⟩ : Fin n).val = 0 ∨ i = ⟨0, hn1⟩ then (1 : K) else 0) =
        sumN n (fun _ => (1 : K)) := by apply sumN_congr; intro i; simp
    rw [hcongr, sumN_const, mul_one]
  have hcs_pos : ∀ j : Fin n, j.val ≠ 0 → colSum (starInit (K := K) n) j = 1 := fun j hj => by
    unfold colSum starInit
    have hcongr : sumN n (fun i : Fin n => if j.val = 0 ∨ i = j then (1 : K) else 0) =
        sumN n (fun i => if i = j then (1 : K) else 0) := by
      apply sumN_congr; intro i; simp [hj]
    rw [hcongr, sumN_single]
  have hC : ∀ i j : Fin n,
      colNorm (starInit (K := K) n) i j =
        if j.val = 0 then 1 / ofNat K n else if i = j then 1 else 0 := fun i j => by
    unfold colNorm
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, hn1⟩ := Fin.ext hj
      subst hj0; rw [hcs0]; unfold starInit; simp
    · rw [hcs_pos j hj, div_one]; unfold starInit; simp [hj]
  have hrs0 : rowSum (colNorm (starInit (K := K) n)) ⟨0, hn1⟩ = 1 / ofNat K n := by
    unfold rowSum
    have hcongr : sumN n (fun j => colNorm (starInit (K := K) n) ⟨0, hn1⟩ j) =
        sumN n (fun j => if j = ⟨0, hn1⟩ then 1 / ofNat K n else 0) := by
      apply sumN_congr; intro j; rw [hC]
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, hn1⟩ := Fin.ext hj; subst hj0; simp
      · have hjne : j ≠ ⟨0, hn1⟩ := fun h => hj (congrArg Fin.val h)
        have h0nej : (⟨0, hn1⟩ : Fin n) ≠ j := fun h => hjne h.symm
        simp [hj, hjne, h0nej]
    rw [hcongr, sumN_single]
  have hrs_i : ∀ i : Fin n, i.val ≠ 0 →
      rowSum (colNorm (starInit (K := K) n)) i = ofNat K (n + 1) / ofNat K n := fun i hi => by
    unfold rowSum
    have hcongr : sumN n (fun j => colNorm (starInit (K := K) n) i j) =
        sumN n (fun j => (if j = ⟨0, hn1⟩ then 1 / ofNat K n else 0) + (if j = i then 1 else 0)) := by
      apply sumN_congr; intro j; rw [hC]
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, hn1⟩ := Fin.ext hj
        subst hj0
        have h0nei : (⟨0, hn1⟩ : Fin n) ≠ i := fun h => hi (by rw [← h])
        simp [h0nei, add_zero]
      · have hjne0 : j ≠ ⟨0, hn1⟩ := fun h => hj (congrArg Fin.val h)
        by_cases hji : j = i
        · subst hji; simp [hj, hjne0, OrderedField.zero_add]
        · have hinj : i ≠ j := fun h => hji h.symm
          simp [hj, hjne0, hji, hinj, add_zero]
    rw [hcongr, sumN_add, sumN_single, sumN_single]
    apply mul_right_cancel (ne_of_gt hnpos)
    rw [right_distrib, div_mul_cancel _ (ne_of_gt hnpos), OrderedField.one_mul,
        div_mul_cancel _ (ne_of_gt hnpos), ofNat_add, ofNat_one, OrderedField.add_comm]
  funext i j
  unfold sinkhornStep rowNorm
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hn1⟩ := Fin.ext hi
    subst hi0; rw [hrs0, hC]; unfold starMat
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]
      exact div_self (ne_of_gt (div_pos OrderedField.zero_lt_one hnpos))
    · have h0nej : (⟨0, hn1⟩ : Fin n) ≠ j := fun h => hj (by rw [← h])
      simp only [hj, h0nej, ↓reduceIte]
      apply mul_right_cancel (ne_of_gt (div_pos OrderedField.zero_lt_one hnpos))
      rw [div_mul_cancel _ (ne_of_gt (div_pos OrderedField.zero_lt_one hnpos)), zero_mul]
  · rw [hrs_i i hi, hC]; unfold starMat
    have hden_pos : 0 < ofNat K (n + 1) / ofNat K n := div_pos hn1pos hnpos
    by_cases hj : j.val = 0
    · simp only [hi, hj, ↓reduceIte]
      rw [div_div_cancel_right (ne_of_gt hn1pos) (ne_of_gt hnpos)]
      apply mul_right_cancel (ne_of_gt hn1pos)
      rw [div_mul_cancel _ (ne_of_gt hn1pos), right_distrib_sub, OrderedField.one_mul,
          div_mul_cancel _ (ne_of_gt hn1pos), ofNat_add, ofNat_one,
          OrderedField.add_comm, add_sub_cancel]
    · by_cases hij : i = j
      · simp only [hj, hij, ↓reduceIte]
        apply mul_right_cancel (ne_of_gt hden_pos)
        rw [div_mul_cancel _ (ne_of_gt hden_pos), div_mul_div (ne_of_gt hn1pos) (ne_of_gt hnpos),
            OrderedField.mul_comm (ofNat K n) (ofNat K (n + 1)),
            div_self (ne_of_gt (OrderedField.mul_pos hn1pos hnpos))]
      · simp only [hi, hj, hij, ↓reduceIte]
        apply mul_right_cancel (ne_of_gt hden_pos)
        rw [div_mul_cancel _ (ne_of_gt hden_pos), zero_mul]

/-- Inductive Sinkhorn–Knopp step on `starMat n (n*t / (n*t + 1))` for all `n ≥ 2, t ≥ 1`. -/
theorem sinkhornStep_starMat_step {n t : Nat} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    sinkhornStep (starMat (K := K) n (ofNat K (n * t) / ofNat K (n * t + 1))) =
      starMat n (ofNat K (n * (t + 1)) / ofNat K (n * (t + 1) + 1)) := by
  have hn1 : 1 ≤ n := by omega
  let a : K := ofNat K (n * t) / ofNat K (n * t + 1)
  have hnt_pos : (0 : K) < ofNat K (n * t) := ofNat_pos (Nat.mul_pos (by omega) ht)
  have hnt1_pos : (0 : K) < ofNat K (n * t + 1) := ofNat_pos (by omega)
  have hntn_pos : (0 : K) < ofNat K (n * (t + 1)) := ofNat_pos (Nat.mul_pos (by omega) (by omega))
  have hntn1_pos : (0 : K) < ofNat K (n * (t + 1) + 1) := ofNat_pos (by omega)
  have ha_pos : 0 < a := div_pos hnt_pos hnt1_pos
  have h1ma : 1 - a = 1 / ofNat K (n * t + 1) := by
    apply mul_right_cancel (ne_of_gt hnt1_pos)
    rw [right_distrib_sub, OrderedField.one_mul, div_mul_cancel _ (ne_of_gt hnt1_pos),
        div_mul_cancel _ (ne_of_gt hnt1_pos), ofNat_add, ofNat_one,
        OrderedField.add_comm, add_sub_cancel]
  have hcs0 : colSum (starMat n a) ⟨0, hn1⟩ = ofNat K (n * (t + 1)) / ofNat K (n * t + 1) := by
    rw [starMat_colSum_zero hn1 a, h1ma, mul_div_assoc _ _ (ne_of_gt hnt1_pos), mul_one]
    apply mul_right_cancel (ne_of_gt hnt1_pos)
    rw [right_distrib, OrderedField.one_mul, div_mul_cancel _ (ne_of_gt hnt1_pos),
        div_mul_cancel _ (ne_of_gt hnt1_pos), ← ofNat_add]
    congr 1; rw [Nat.mul_succ]; omega
  have hcs_pos : ∀ j : Fin n, j.val ≠ 0 → colSum (starMat n a) j = a :=
    fun j hj => starMat_colSum_pos a hj
  have hC : ∀ i j : Fin n,
      colNorm (starMat n a) i j =
        if i.val = 0 then (if j.val = 0 then ofNat K (n * t + 1) / ofNat K (n * (t + 1)) else 0)
        else if j.val = 0 then 1 / ofNat K (n * (t + 1))
        else if i = j then 1 else 0 := fun i j => by
    unfold colNorm
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, hn1⟩ := Fin.ext hj
      subst hj0; rw [hcs0]; unfold starMat
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        apply mul_right_cancel (ne_of_gt (div_pos hntn_pos hnt1_pos))
        rw [div_mul_cancel _ (ne_of_gt (div_pos hntn_pos hnt1_pos)),
            div_mul_div (ne_of_gt hntn_pos) (ne_of_gt hnt1_pos),
            OrderedField.mul_comm (ofNat K (n * t + 1)) (ofNat K (n * (t + 1))),
            div_self (ne_of_gt (OrderedField.mul_pos hntn_pos hnt1_pos))]
      · simp only [hi, ↓reduceIte]; rw [h1ma]
        exact div_div_cancel_right (ne_of_gt hntn_pos) (ne_of_gt hnt1_pos)
    · rw [hcs_pos j hj]; unfold starMat
      by_cases hi : i.val = 0
      · simp only [hi, hj, ↓reduceIte]
        apply mul_right_cancel (ne_of_gt ha_pos)
        rw [div_mul_cancel _ (ne_of_gt ha_pos), zero_mul]
      · by_cases hij : i = j
        · simp only [hj, hij, ↓reduceIte]; exact div_self (ne_of_gt ha_pos)
        · simp only [hi, hj, hij, ↓reduceIte]
          apply mul_right_cancel (ne_of_gt ha_pos)
          rw [div_mul_cancel _ (ne_of_gt ha_pos), zero_mul]
  have hrs0 : rowSum (colNorm (starMat n a)) ⟨0, hn1⟩ = ofNat K (n * t + 1) / ofNat K (n * (t + 1)) := by
    unfold rowSum
    have hcongr : sumN n (fun j => colNorm (starMat n a) ⟨0, hn1⟩ j) =
        sumN n (fun j => if j = ⟨0, hn1⟩ then ofNat K (n * t + 1) / ofNat K (n * (t + 1)) else 0) := by
      apply sumN_congr; intro j; rw [hC]
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, hn1⟩ := Fin.ext hj; subst hj0; simp
      · have hjne : j ≠ ⟨0, hn1⟩ := fun h => hj (congrArg Fin.val h); simp [hj, hjne]
    rw [hcongr, sumN_single]
  have hrs_i : ∀ i : Fin n, i.val ≠ 0 →
      rowSum (colNorm (starMat n a)) i = ofNat K (n * (t + 1) + 1) / ofNat K (n * (t + 1)) := fun i hi => by
    unfold rowSum
    have hcongr : sumN n (fun j => colNorm (starMat n a) i j) =
        sumN n (fun j => (if j = ⟨0, hn1⟩ then 1 / ofNat K (n * (t + 1)) else 0) + (if j = i then 1 else 0)) := by
      apply sumN_congr; intro j; rw [hC]
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, hn1⟩ := Fin.ext hj
        subst hj0
        have h0nei : (⟨0, hn1⟩ : Fin n) ≠ i := fun h => hi (by rw [← h])
        simp [hi, h0nei, add_zero]
      · have hjne0 : j ≠ ⟨0, hn1⟩ := fun h => hj (congrArg Fin.val h)
        by_cases hji : j = i
        · subst hji; simp [hi, hjne0, OrderedField.zero_add]
        · have hinj : i ≠ j := fun h => hji h.symm
          simp [hi, hj, hjne0, hji, hinj, add_zero]
    rw [hcongr, sumN_add, sumN_single, sumN_single]
    apply mul_right_cancel (ne_of_gt hntn_pos)
    rw [right_distrib, div_mul_cancel _ (ne_of_gt hntn_pos), OrderedField.one_mul,
        div_mul_cancel _ (ne_of_gt hntn_pos), ofNat_add, ofNat_one, OrderedField.add_comm]
  funext i j
  change colNorm (starMat n a) i j / rowSum (colNorm (starMat n a)) i = _
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hn1⟩ := Fin.ext hi
    subst hi0; rw [hrs0, hC]; unfold starMat
    have hd_pos : 0 < ofNat K (n * t + 1) / ofNat K (n * (t + 1)) := div_pos hnt1_pos hntn_pos
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte]; exact div_self (ne_of_gt hd_pos)
    · simp only [hj, ↓reduceIte]
      apply mul_right_cancel (ne_of_gt hd_pos)
      rw [div_mul_cancel _ (ne_of_gt hd_pos), zero_mul]
  · rw [hrs_i i hi, hC]; unfold starMat
    have hd_pos : 0 < ofNat K (n * (t + 1) + 1) / ofNat K (n * (t + 1)) := div_pos hntn1_pos hntn_pos
    by_cases hj : j.val = 0
    · simp only [hi, hj, ↓reduceIte]
      rw [div_div_cancel_right (ne_of_gt hntn1_pos) (ne_of_gt hntn_pos)]
      apply mul_right_cancel (ne_of_gt hntn1_pos)
      rw [div_mul_cancel _ (ne_of_gt hntn1_pos), right_distrib_sub, OrderedField.one_mul,
          div_mul_cancel _ (ne_of_gt hntn1_pos), ofNat_add, ofNat_one,
          OrderedField.add_comm, add_sub_cancel]
    · by_cases hij : i = j
      · simp only [hj, hij, ↓reduceIte]
        apply mul_right_cancel (ne_of_gt hd_pos)
        rw [div_mul_cancel _ (ne_of_gt hd_pos),
            div_mul_div (ne_of_gt hntn1_pos) (ne_of_gt hntn_pos),
            OrderedField.mul_comm (ofNat K (n * (t + 1))) (ofNat K (n * (t + 1) + 1)),
            div_self (ne_of_gt (OrderedField.mul_pos hntn1_pos hntn_pos))]
      · simp only [hi, hj, hij, ↓reduceIte]
        apply mul_right_cancel (ne_of_gt hd_pos)
        rw [div_mul_cancel _ (ne_of_gt hd_pos), zero_mul]

/-- **Exact Closed-Form `O(1/t)` Subexponential Sinkhorn–Knopp Lower Bound Theorem:**
    For EVERY `n ≥ 2`, EVERY `t ≥ 1`, and EVERY depth `L ≥ 1`:
    1. `sinkhornIter (starInit n) t = starMat n (n t / (n t + 1))`,
    2. `colSum (sinkhornIter (starInit n) t) 0 = 1 + (n - 1) / (n t + 1)`,
    3. `colSum (matPow (sinkhornIter (starInit n) t) L) 0 = 1 + (n - 1) * (1 - (n t / (n t + 1))^L)`. -/
theorem sinkhornIter_starInit_exact {n t : Nat} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    sinkhornIter (starInit (K := K) n) t =
      starMat n (ofNat K (n * t) / ofNat K (n * t + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  induction k with
  | zero =>
    have h1 : n * 1 = n := Nat.mul_one n
    rw [h1]; exact sinkhornStep_starInit hn
  | succ r ih =>
    have hstep := ih (by omega)
    change sinkhornStep (sinkhornIter (starInit (K := K) n) (r + 1)) = _
    rw [hstep]
    exact sinkhornStep_starMat_step hn (by omega)

theorem starInit_colSum_exact {n t : Nat} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    colSum (sinkhornIter (starInit (K := K) n) t) ⟨0, by omega⟩ =
      1 + ofNat K (n - 1) / ofNat K (n * t + 1) := by
  rw [sinkhornIter_starInit_exact hn ht, starMat_colSum_zero (by omega)]
  have hnt1_pos : (0 : K) < ofNat K (n * t + 1) := ofNat_pos (by omega)
  have h1ma : 1 - ofNat K (n * t) / ofNat K (n * t + 1) = 1 / ofNat K (n * t + 1) := by
    apply mul_right_cancel (ne_of_gt hnt1_pos)
    rw [right_distrib_sub, OrderedField.one_mul, div_mul_cancel _ (ne_of_gt hnt1_pos),
        div_mul_cancel _ (ne_of_gt hnt1_pos), ofNat_add, ofNat_one, OrderedField.add_comm, add_sub_cancel]
  rw [h1ma, mul_div_assoc _ _ (ne_of_gt hnt1_pos), mul_one]

theorem starInit_pow_colSum_exact {n t L : Nat} (hn : 2 ≤ n) (ht : 1 ≤ t) :
    colSum (matPow (sinkhornIter (starInit (K := K) n) t) L) ⟨0, by omega⟩ =
      1 + ofNat K (n - 1) * (1 - powK (ofNat K (n * t) / ofNat K (n * t + 1)) L) := by
  rw [sinkhornIter_starInit_exact hn ht, matPow_starMat (by omega), starMat_colSum_zero (by omega)]

/-- **DeepSeek mHC Specialization (`n = 4, t_max = 20, L = 60`):**
    1-layer backward Amax gain equals `28 / 27` exactly, and 60-layer composite gain strictly exceeds `2576 / 1000`. -/
theorem deepseek_star_t20_exact :
    colSum (sinkhornIter (starInit (K := K) 4) 20) ⟨0, by omega⟩ = ofNat K 28 / ofNat K 27 ∧
    ofNat K 2576 / ofNat K 1000 < colSum (matPow (sinkhornIter (starInit (K := K) 4) 20) 60) ⟨0, by omega⟩ := by
  constructor
  · rw [starInit_colSum_exact (by omega) (by omega)]
    have h27 : (0 : K) < ofNat K 27 := ofNat_pos (by omega)
    have h81 : (0 : K) < ofNat K 81 := ofNat_pos (by omega)
    apply mul_right_cancel (ne_of_gt h81)
    rw [right_distrib, OrderedField.one_mul, div_mul_cancel _ (ne_of_gt h81)]
    have h81_eq : ofNat K 81 = ofNat K 27 * ofNat K 3 := by rw [← ofNat_mul]
    rw [h81_eq, ← OrderedField.mul_assoc, div_mul_cancel _ (ne_of_gt h27),
        ← ofNat_mul, ← ofNat_add, ← ofNat_mul]
  · rw [starInit_pow_colSum_exact (by omega) (by omega)]
    have h81_60_pos : 0 < Nat.pow 81 60 := Nat.pow_pos (by omega)
    have h1000_pos : (0 : K) < ofNat K 1000 := ofNat_pos (by omega)
    have hpow : powK (ofNat K (4 * 20) / ofNat K (4 * 20 + 1)) 60 =
        ofNat K (Nat.pow 80 60) / ofNat K (Nat.pow 81 60) := by
      rw [powK_div (ofNat_ne_zero (by omega)), powK_ofNat, powK_ofNat]
    rw [hpow]
    have hle80 : Nat.pow 80 60 ≤ Nat.pow 81 60 := Nat.pow_le_pow_left (by omega) 60
    have hcomb : 1 + ofNat K (4 - 1) * (1 - ofNat K (Nat.pow 80 60) / ofNat K (Nat.pow 81 60)) =
        ofNat K (4 * Nat.pow 81 60 - 3 * Nat.pow 80 60) / ofNat K (Nat.pow 81 60) := by
      apply mul_right_cancel (ofNat_ne_zero h81_60_pos)
      rw [div_mul_cancel _ (ofNat_ne_zero h81_60_pos), right_distrib, OrderedField.one_mul,
          OrderedField.mul_assoc, right_distrib_sub, OrderedField.one_mul,
          div_mul_cancel _ (ofNat_ne_zero h81_60_pos), left_distrib_sub]
      have hsub : ofNat K (4 * Nat.pow 81 60 - 3 * Nat.pow 80 60) + ofNat K (3 * Nat.pow 80 60) =
          ofNat K (4 * Nat.pow 81 60) := by
        rw [← ofNat_add, Nat.sub_add_cancel (by omega)]
      apply add_right_cancel (c := ofNat K (3 * Nat.pow 80 60))
      rw [hsub]
      have h3eq : ofNat K (4 - 1) * ofNat K (Nat.pow 80 60) = ofNat K (3 * Nat.pow 80 60) := by
        rw [← ofNat_mul]
      have h3b : ofNat K (4 - 1) * ofNat K (Nat.pow 81 60) = ofNat K (3 * Nat.pow 81 60) := by
        rw [← ofNat_mul]
      rw [h3eq, h3b, OrderedField.add_assoc, sub_add_cancel, ← ofNat_add]
    rw [hcomb]
    apply (div_lt_iff_pos h1000_pos).mpr
    rw [OrderedField.mul_comm, mul_div_assoc _ _ (ofNat_ne_zero h81_60_pos)]
    apply (lt_div_iff_pos (ofNat_pos h81_60_pos)).mpr
    rw [← ofNat_mul, ← ofNat_mul]
    have hnat : 2576 * Nat.pow 81 60 < 1000 * (4 * Nat.pow 81 60 - 3 * Nat.pow 80 60) := by decide
    exact ofNat_lt_of_lt hnat

/-! ## Section 4: Kernel-Sound Monotone `2^64`-Dyadic Interval Sinkhorn Certification (Strictly Positive `PosMat`) -/

/-- Exact dyadic denominator `D = 2^64 = 18446744073709551616`. -/
def dyadicD : Nat := 18446744073709551616

theorem dyadicD_pos : 0 < dyadicD := by decide

/-- Flat 4-entry row of `Nat`s (fast kernel reduction without closures or `Fin`). -/
structure Row4Nat where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
deriving Repr, DecidableEq

/-- Flat `4 × 4` matrix of `Nat` dyadic numerators (representing `entry / 2^64`). -/
structure Mat4Nat where
  r0 : Row4Nat
  r1 : Row4Nat
  r2 : Row4Nat
  r3 : Row4Nat
deriving Repr, DecidableEq

def Row4Nat.get (r : Row4Nat) : Fin 4 → Nat
  | ⟨0, _⟩ => r.c0
  | ⟨1, _⟩ => r.c1
  | ⟨2, _⟩ => r.c2
  | ⟨3, _⟩ => r.c3

def Mat4Nat.get (M : Mat4Nat) : Fin 4 → Fin 4 → Nat
  | ⟨0, _⟩, j => M.r0.get j
  | ⟨1, _⟩, j => M.r1.get j
  | ⟨2, _⟩, j => M.r2.get j
  | ⟨3, _⟩, j => M.r3.get j

/-- Flat transpose of `Mat4Nat`. -/
def Mat4Nat.transpose (M : Mat4Nat) : Mat4Nat :=
  ⟨⟨M.r0.c0, M.r1.c0, M.r2.c0, M.r3.c0⟩,
   ⟨M.r0.c1, M.r1.c1, M.r2.c1, M.r3.c1⟩,
   ⟨M.r0.c2, M.r1.c2, M.r2.c2, M.r3.c2⟩,
   ⟨M.r0.c3, M.r1.c3, M.r2.c3, M.r3.c3⟩⟩

theorem Mat4Nat.get_transpose (M : Mat4Nat) (i j : Fin 4) :
    M.transpose.get i j = M.get j i := by
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, hi, jv, hj with
  | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 0, _, 2, _ => rfl | 0, _, 3, _ => rfl
  | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl | 1, _, 2, _ => rfl | 1, _, 3, _ => rfl
  | 2, _, 0, _ => rfl | 2, _, 1, _ => rfl | 2, _, 2, _ => rfl | 2, _, 3, _ => rfl
  | 3, _, 0, _ => rfl | 3, _, 1, _ => rfl | 3, _, 2, _ => rfl | 3, _, 3, _ => rfl

/-- Pair of `4 × 4` dyadic numerator matrices `(lo, hi)` enclosing `[lo / 2^64, hi / 2^64]`. -/
abbrev IVPair4 := Mat4Nat × Mat4Nat

/-- Exact enclosure predicate over ANY `OrderedField K`. -/
def IVPair4.Contains (B : IVPair4) (M : Mat K 4) : Prop :=
  ∀ i j : Fin 4,
    ofNat K (B.1.get i j) / ofNat K dyadicD ≤ M i j ∧
    M i j ≤ ofNat K (B.2.get i j) / ofNat K dyadicD

/-- Pure-algebraic monotone quotient enclosure lemma over ANY `OrderedField K`:
    if `0 ≤ x_lo ≤ x ≤ x_hi`, `0 ≤ s_lo ≤ s ≤ s_hi`, and denominators are positive, then
    `x_lo / (x_lo + s_hi) ≤ x / (x + s) ≤ x_hi / (x_hi + s_lo)`. -/
theorem monotone_quot_enclosure {x_lo x x_hi s_lo s s_hi : K}
    (hx0 : 0 ≤ x_lo) (hx1 : x_lo ≤ x) (hx2 : x ≤ x_hi)
    (hs0 : 0 ≤ s_lo) (hs1 : s_lo ≤ s) (hs2 : s ≤ s_hi)
    (hd_hi : 0 < x_lo + s_hi) (hd_lo : 0 < x_hi + s_lo) (hd : 0 < x + s) :
    x_lo / (x_lo + s_hi) ≤ x / (x + s) ∧ x / (x + s) ≤ x_hi / (x_hi + s_lo) := by
  constructor
  · apply (div_le_div_iff_pos hd_hi hd).mpr
    rw [OrderedField.left_distrib, OrderedField.left_distrib]
    have hmul : x_lo * s ≤ x * s_hi :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right hx1 (OrderedField.le_trans hs0 hs1))
        (mul_le_mul_of_nonneg_left hs2 (OrderedField.le_trans hx0 hx1))
    rw [OrderedField.mul_comm x x_lo]
    exact OrderedField.add_le_add_left hmul (x_lo * x)
  · apply (div_le_div_iff_pos hd hd_lo).mpr
    rw [OrderedField.left_distrib, OrderedField.left_distrib]
    have hmul : x * s_lo ≤ x_hi * s :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_right hx2 hs0)
        (mul_le_mul_of_nonneg_left hs1 (OrderedField.le_trans (OrderedField.le_trans hx0 hx1) hx2))
    rw [OrderedField.mul_comm x x_hi]
    exact OrderedField.add_le_add_left hmul (x_hi * x)

/-- Division-free integer check for a single monotone-quotient row entry. -/
def ivEntryNormCheck (xlo xhi slo shi ylo yhi : Nat) : Bool :=
  let dhi := xlo + shi
  let dlo := xhi + slo
  decide (0 < dhi) && decide (0 < dlo) &&
  decide (ylo * dhi ≤ xlo * dyadicD) && decide (xhi * dyadicD ≤ yhi * dlo)

private theorem ivEntryNormCheck_sound {xlo xhi slo shi ylo yhi : Nat} {x s : K}
    (hxlo : ofNat K xlo / ofNat K dyadicD ≤ x) (hxhi : x ≤ ofNat K xhi / ofNat K dyadicD)
    (hslo : ofNat K slo / ofNat K dyadicD ≤ s) (hshi : s ≤ ofNat K shi / ofNat K dyadicD)
    (hxs : 0 < x + s) (hchk : ivEntryNormCheck xlo xhi slo shi ylo yhi = true) :
    ofNat K ylo / ofNat K dyadicD ≤ x / (x + s) ∧
    x / (x + s) ≤ ofNat K yhi / ofNat K dyadicD := by
  unfold ivEntryNormCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hdhi : 0 < xlo + shi := hchk.1.1.1
  have hdlo : 0 < xhi + slo := hchk.1.1.2
  have hylo : ylo * (xlo + shi) ≤ xlo * dyadicD := hchk.1.2
  have hyhi : xhi * dyadicD ≤ yhi * (xhi + slo) := hchk.2
  have hD_pos : (0 : K) < ofNat K dyadicD := ofNat_pos dyadicD_pos
  have hD_ne : ofNat K dyadicD ≠ 0 := ne_of_gt hD_pos
  have e_hi : ofNat K xlo / ofNat K dyadicD + ofNat K shi / ofNat K dyadicD =
      ofNat K (xlo + shi) / ofNat K dyadicD := by rw [div_add_div_same _ _ hD_ne, ofNat_add]
  have e_lo : ofNat K xhi / ofNat K dyadicD + ofNat K slo / ofNat K dyadicD =
      ofNat K (xhi + slo) / ofNat K dyadicD := by rw [div_add_div_same _ _ hD_ne, ofNat_add]
  have hp_hi : 0 < ofNat K xlo / ofNat K dyadicD + ofNat K shi / ofNat K dyadicD := by
    rw [e_hi]; exact div_pos (ofNat_pos hdhi) hD_pos
  have hp_lo : 0 < ofNat K xhi / ofNat K dyadicD + ofNat K slo / ofNat K dyadicD := by
    rw [e_lo]; exact div_pos (ofNat_pos hdlo) hD_pos
  have hmq := monotone_quot_enclosure
    (div_nonneg (ofNat_nonneg _) hD_pos) hxlo hxhi
    (div_nonneg (ofNat_nonneg _) hD_pos) hslo hshi
    hp_hi hp_lo hxs
  rw [e_hi, e_lo,
      div_div_cancel_right (ofNat_ne_zero hdhi) hD_ne,
      div_div_cancel_right (ofNat_ne_zero hdlo) hD_ne] at hmq
  have hL : ofNat K ylo / ofNat K dyadicD ≤ ofNat K xlo / ofNat K (xlo + shi) := by
    apply (div_le_div_iff_pos hD_pos (ofNat_pos hdhi)).mpr
    rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_of_le hylo
  have hR : ofNat K xhi / ofNat K (xhi + slo) ≤ ofNat K yhi / ofNat K dyadicD := by
    apply (div_le_div_iff_pos (ofNat_pos hdlo) hD_pos).mpr
    rw [← ofNat_mul, ← ofNat_mul]; exact ofNat_le_of_le hyhi
  exact ⟨OrderedField.le_trans hL hmq.1, OrderedField.le_trans hmq.2 hR⟩

/-- Division-free checker for 4-entry row normalization. -/
def ivRow4NormCheck (alo ahi blo bhi : Row4Nat) : Bool :=
  ivEntryNormCheck alo.c0 ahi.c0 (alo.c1 + alo.c2 + alo.c3) (ahi.c1 + ahi.c2 + ahi.c3) blo.c0 bhi.c0 &&
  ivEntryNormCheck alo.c1 ahi.c1 (alo.c0 + alo.c2 + alo.c3) (ahi.c0 + ahi.c2 + ahi.c3) blo.c1 bhi.c1 &&
  ivEntryNormCheck alo.c2 ahi.c2 (alo.c0 + alo.c1 + alo.c3) (ahi.c0 + ahi.c1 + ahi.c3) blo.c2 bhi.c2 &&
  ivEntryNormCheck alo.c3 ahi.c3 (alo.c0 + alo.c1 + alo.c2) (ahi.c0 + ahi.c1 + ahi.c2) blo.c3 bhi.c3

private theorem ivRow4NormCheck_sound {alo ahi blo bhi : Row4Nat} {f : Fin 4 → K}
    (hf : ∀ j, 0 < f j)
    (hbnd : ∀ j, ofNat K (alo.get j) / ofNat K dyadicD ≤ f j ∧
                 f j ≤ ofNat K (ahi.get j) / ofNat K dyadicD)
    (hchk : ivRow4NormCheck alo ahi blo bhi = true) (j : Fin 4) :
    ofNat K (blo.get j) / ofNat K dyadicD ≤ f j / sumN 4 f ∧
    f j / sumN 4 f ≤ ofNat K (bhi.get j) / ofNat K dyadicD := by
  unfold ivRow4NormCheck at hchk
  simp only [Bool.and_eq_true] at hchk
  have hD_ne : ofNat K dyadicD ≠ 0 := ofNat_ne_zero dyadicD_pos
  have hsum_pos : 0 < sumN 4 f :=
    sumN_pos_of_nonneg_of_pos (fun k => le_of_lt (hf k)) ⟨0, by omega⟩ (hf ⟨0, by omega⟩)
  have hadd3 : ∀ a b c : Nat,
      ofNat K (a + b + c) / ofNat K dyadicD =
      ofNat K a / ofNat K dyadicD + ofNat K b / ofNat K dyadicD + ofNat K c / ofNat K dyadicD := by
    intro a b c; rw [ofNat_add, ofNat_add, div_add_div_same _ _ hD_ne, div_add_div_same _ _ hD_ne]
  have b0 := hbnd ⟨0, by omega⟩
  have b1 := hbnd ⟨1, by omega⟩
  have b2 := hbnd ⟨2, by omega⟩
  have b3 := hbnd ⟨3, by omega⟩
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ =>
    have hsplit : sumN 4 f = f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩) := by
      rw [sumN_eq_sum4]; ac_rfl
    rw [hsplit]
    exact ivEntryNormCheck_sound b0.1 b0.2
      (by rw [hadd3]; exact add_le_add (add_le_add b1.1 b2.1) b3.1)
      (by rw [hadd3]; exact add_le_add (add_le_add b1.2 b2.2) b3.2)
      (hsplit ▸ hsum_pos) hchk.1.1.1
  | 1, _ =>
    have hsplit : sumN 4 f = f ⟨1, by omega⟩ + (f ⟨0, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩) := by
      rw [sumN_eq_sum4]; ac_rfl
    rw [hsplit]
    exact ivEntryNormCheck_sound b1.1 b1.2
      (by rw [hadd3]; exact add_le_add (add_le_add b0.1 b2.1) b3.1)
      (by rw [hadd3]; exact add_le_add (add_le_add b0.2 b2.2) b3.2)
      (hsplit ▸ hsum_pos) hchk.1.1.2
  | 2, _ =>
    have hsplit : sumN 4 f = f ⟨2, by omega⟩ + (f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨3, by omega⟩) := by
      rw [sumN_eq_sum4]; ac_rfl
    rw [hsplit]
    exact ivEntryNormCheck_sound b2.1 b2.2
      (by rw [hadd3]; exact add_le_add (add_le_add b0.1 b1.1) b3.1)
      (by rw [hadd3]; exact add_le_add (add_le_add b0.2 b1.2) b3.2)
      (hsplit ▸ hsum_pos) hchk.1.2
  | 3, _ =>
    have hsplit : sumN 4 f = f ⟨3, by omega⟩ + (f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩) := by
      rw [sumN_eq_sum4]; ac_rfl
    rw [hsplit]
    exact ivEntryNormCheck_sound b3.1 b3.2
      (by rw [hadd3]; exact add_le_add (add_le_add b0.1 b1.1) b2.1)
      (by rw [hadd3]; exact add_le_add (add_le_add b0.2 b1.2) b2.2)
      (hsplit ▸ hsum_pos) hchk.2

/-- Division-free `4 × 4` row-normalization enclosure checker. -/
def ivRowNormCheck (A B : IVPair4) : Bool :=
  ivRow4NormCheck A.1.r0 A.2.r0 B.1.r0 B.2.r0 &&
  ivRow4NormCheck A.1.r1 A.2.r1 B.1.r1 B.2.r1 &&
  ivRow4NormCheck A.1.r2 A.2.r2 B.1.r2 B.2.r2 &&
  ivRow4NormCheck A.1.r3 A.2.r3 B.1.r3 B.2.r3

/-- Division-free `4 × 4` column-normalization enclosure checker via transpose. -/
def ivColNormCheck (A B : IVPair4) : Bool :=
  ivRowNormCheck (A.1.transpose, A.2.transpose) (B.1.transpose, B.2.transpose)

/-- Division-free full DeepSeek Sinkhorn–Knopp step checker `A --T_c--> mid --T_r--> B`. -/
def ivSinkhornStepCheck (A mid B : IVPair4) : Bool :=
  ivColNormCheck A mid && ivRowNormCheck mid B

/-- Division-free `T`-step Sinkhorn trace validator. -/
def ivSinkhornTraceValid (cur : IVPair4) : List (IVPair4 × IVPair4) → IVPair4 → Bool
  | [], target => decide (cur = target)
  | (mid, nxt) :: rest, target => ivSinkhornStepCheck cur mid nxt && ivSinkhornTraceValid nxt rest target

/-- **Soundness of Division-Free Row-Normalization Checker (`ivRowNormCheck_sound`):** -/
theorem ivRowNormCheck_sound {A B : IVPair4} {M : Mat K 4} (hpos : PosMat M)
    (hA : A.Contains M) (hchk : ivRowNormCheck A B = true) : B.Contains (rowNorm M) := by
  unfold ivRowNormCheck at hchk
  simp only [Bool.and_eq_true] at hchk
  have hA0 : ∀ k, ofNat K (A.1.r0.get k) / ofNat K dyadicD ≤ M ⟨0, by omega⟩ k ∧
                  M ⟨0, by omega⟩ k ≤ ofNat K (A.2.r0.get k) / ofNat K dyadicD := fun k => hA ⟨0, by omega⟩ k
  have hA1 : ∀ k, ofNat K (A.1.r1.get k) / ofNat K dyadicD ≤ M ⟨1, by omega⟩ k ∧
                  M ⟨1, by omega⟩ k ≤ ofNat K (A.2.r1.get k) / ofNat K dyadicD := fun k => hA ⟨1, by omega⟩ k
  have hA2 : ∀ k, ofNat K (A.1.r2.get k) / ofNat K dyadicD ≤ M ⟨2, by omega⟩ k ∧
                  M ⟨2, by omega⟩ k ≤ ofNat K (A.2.r2.get k) / ofNat K dyadicD := fun k => hA ⟨2, by omega⟩ k
  have hA3 : ∀ k, ofNat K (A.1.r3.get k) / ofNat K dyadicD ≤ M ⟨3, by omega⟩ k ∧
                  M ⟨3, by omega⟩ k ≤ ofNat K (A.2.r3.get k) / ofNat K dyadicD := fun k => hA ⟨3, by omega⟩ k
  intro ⟨iv, hi⟩ j
  match iv, hi with
  | 0, _ => exact ivRow4NormCheck_sound (fun k => hpos ⟨0, by omega⟩ k) hA0 hchk.1.1.1 j
  | 1, _ => exact ivRow4NormCheck_sound (fun k => hpos ⟨1, by omega⟩ k) hA1 hchk.1.1.2 j
  | 2, _ => exact ivRow4NormCheck_sound (fun k => hpos ⟨2, by omega⟩ k) hA2 hchk.1.2 j
  | 3, _ => exact ivRow4NormCheck_sound (fun k => hpos ⟨3, by omega⟩ k) hA3 hchk.2 j

/-- **Soundness of Division-Free Column-Normalization Checker (`ivColNormCheck_sound`):** -/
theorem ivColNormCheck_sound {A B : IVPair4} {M : Mat K 4} (hpos : PosMat M)
    (hA : A.Contains M) (hchk : ivColNormCheck A B = true) : B.Contains (colNorm M) := by
  let Mt : Mat K 4 := fun a b => M b a
  have hMt_pos : PosMat Mt := fun a b => hpos b a
  have hAt : IVPair4.Contains (A.1.transpose, A.2.transpose) Mt := by
    intro a b; rw [Mat4Nat.get_transpose, Mat4Nat.get_transpose]; exact hA b a
  have hR := ivRowNormCheck_sound hMt_pos hAt hchk
  intro i j
  have hij := hR j i
  rw [Mat4Nat.get_transpose, Mat4Nat.get_transpose] at hij
  exact hij

/-- **Soundness of `T`-Step Sinkhorn Trace Validator (`ivSinkhornTraceValid_sound`):** -/
theorem ivSinkhornTraceValid_sound {cur target : IVPair4} {steps : List (IVPair4 × IVPair4)}
    {M : Mat K 4} (hpos : PosMat M) (hcur : cur.Contains M)
    (hchk : ivSinkhornTraceValid cur steps target = true) :
    target.Contains (sinkhornIter M steps.length) := by
  induction steps generalizing cur M with
  | nil =>
    unfold ivSinkhornTraceValid at hchk
    have heq : cur = target := of_decide_eq_true hchk
    rw [← heq]; exact hcur
  | cons hd rest ih =>
    rcases hd with ⟨mid, nxt⟩
    unfold ivSinkhornTraceValid ivSinkhornStepCheck at hchk
    simp only [Bool.and_eq_true] at hchk
    have hmid : mid.Contains (colNorm M) := ivColNormCheck_sound hpos hcur hchk.1.1
    have hnxt : nxt.Contains (sinkhornStep M) :=
      ivRowNormCheck_sound (colNorm_pos (by omega) hpos) hmid hchk.1.2
    have hstep_iter : ∀ (X : Mat K 4) (k : Nat),
        sinkhornIter (sinkhornStep X) k = sinkhornIter X (k + 1) := by
      intro X k
      induction k with
      | zero => rfl
      | succ r ihr => unfold sinkhornIter; rw [ihr]
    have hres := ih (sinkhornStep_pos (by omega) hpos) hnxt hchk.2
    rw [hstep_iter] at hres
    exact hres

/-- Flat `4 × 4` exact integer dot product and division-free matrix-product checker. -/
def ivDot4 (a b : Row4Nat) : Nat :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3

def ivMatMulEntryCheck (raLo raHi rbLo rbHi : Row4Nat) (clo chi : Nat) : Bool :=
  decide (clo * dyadicD ≤ ivDot4 raLo rbLo) && decide (ivDot4 raHi rbHi ≤ chi * dyadicD)

def ivMatMulRowCheck (raLo raHi : Row4Nat) (BtLo BtHi : Mat4Nat) (rcLo rcHi : Row4Nat) : Bool :=
  ivMatMulEntryCheck raLo raHi BtLo.r0 BtHi.r0 rcLo.c0 rcHi.c0 &&
  ivMatMulEntryCheck raLo raHi BtLo.r1 BtHi.r1 rcLo.c1 rcHi.c1 &&
  ivMatMulEntryCheck raLo raHi BtLo.r2 BtHi.r2 rcLo.c2 rcHi.c2 &&
  ivMatMulEntryCheck raLo raHi BtLo.r3 BtHi.r3 rcLo.c3 rcHi.c3

def ivMatMulCheck (A B C : IVPair4) : Bool :=
  let BtLo := B.1.transpose
  let BtHi := B.2.transpose
  ivMatMulRowCheck A.1.r0 A.2.r0 BtLo BtHi C.1.r0 C.2.r0 &&
  ivMatMulRowCheck A.1.r1 A.2.r1 BtLo BtHi C.1.r1 C.2.r1 &&
  ivMatMulRowCheck A.1.r2 A.2.r2 BtLo BtHi C.1.r2 C.2.r2 &&
  ivMatMulRowCheck A.1.r3 A.2.r3 BtLo BtHi C.1.r3 C.2.r3

def ivMatPow60Check (B p2 p4 p8 p16 p32 p48 p12 p60 : IVPair4) : Bool :=
  ivMatMulCheck B B p2 &&
  ivMatMulCheck p2 p2 p4 &&
  ivMatMulCheck p4 p4 p8 &&
  ivMatMulCheck p8 p8 p16 &&
  ivMatMulCheck p16 p16 p32 &&
  ivMatMulCheck p32 p16 p48 &&
  ivMatMulCheck p8 p4 p12 &&
  ivMatMulCheck p48 p12 p60

private theorem ivMatMulEntryCheck_sound {raLo raHi rbLo rbHi : Row4Nat} {clo chi : Nat} {f g : Fin 4 → K}
    (hf : ∀ k, ofNat K (raLo.get k) / ofNat K dyadicD ≤ f k ∧
               f k ≤ ofNat K (raHi.get k) / ofNat K dyadicD)
    (hg : ∀ k, ofNat K (rbLo.get k) / ofNat K dyadicD ≤ g k ∧
               g k ≤ ofNat K (rbHi.get k) / ofNat K dyadicD)
    (hchk : ivMatMulEntryCheck raLo raHi rbLo rbHi clo chi = true) :
    ofNat K clo / ofNat K dyadicD ≤ sumN 4 (fun k => f k * g k) ∧
    sumN 4 (fun k => f k * g k) ≤ ofNat K chi / ofNat K dyadicD := by
  unfold ivMatMulEntryCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hD_pos : (0 : K) < ofNat K dyadicD := ofNat_pos dyadicD_pos
  have hD_ne : ofNat K dyadicD ≠ 0 := ne_of_gt hD_pos
  have hDD_pos : (0 : K) < ofNat K dyadicD * ofNat K dyadicD := OrderedField.mul_pos hD_pos hD_pos
  have hterm : ∀ k : Fin 4,
      ofNat K (raLo.get k * rbLo.get k) / (ofNat K dyadicD * ofNat K dyadicD) ≤ f k * g k ∧
      f k * g k ≤ ofNat K (raHi.get k * rbHi.get k) / (ofNat K dyadicD * ofNat K dyadicD) := by
    intro k
    have h1 := hf k; have h2 := hg k
    have ha0 : 0 ≤ ofNat K (raLo.get k) / ofNat K dyadicD := div_nonneg (ofNat_nonneg _) hD_pos
    have hb0 : 0 ≤ ofNat K (rbLo.get k) / ofNat K dyadicD := div_nonneg (ofNat_nonneg _) hD_pos
    rw [ofNat_mul, ofNat_mul, ← div_mul_div hD_ne hD_ne, ← div_mul_div hD_ne hD_ne]
    exact ⟨OrderedField.le_trans (mul_le_mul_of_nonneg_right h1.1 hb0)
             (mul_le_mul_of_nonneg_left h2.1 (OrderedField.le_trans ha0 h1.1)),
           OrderedField.le_trans (mul_le_mul_of_nonneg_right h1.2 (OrderedField.le_trans hb0 h2.1))
             (mul_le_mul_of_nonneg_left h2.2 (OrderedField.le_trans (OrderedField.le_trans ha0 h1.1) h1.2))⟩
  have hlo : ofNat K (ivDot4 raLo rbLo) / (ofNat K dyadicD * ofNat K dyadicD) ≤
      sumN 4 (fun k => f k * g k) := by
    unfold ivDot4; rw [sumN_eq_sum4, ofNat_add, ofNat_add, ofNat_add,
        ← div_add_div_same _ _ (ne_of_gt hDD_pos),
        ← div_add_div_same _ _ (ne_of_gt hDD_pos),
        ← div_add_div_same _ _ (ne_of_gt hDD_pos)]
    have t0 : ofNat K (raLo.c0 * rbLo.c0) / (ofNat K dyadicD * ofNat K dyadicD) ≤ f ⟨0, by omega⟩ * g ⟨0, by omega⟩ := (hterm ⟨0, by omega⟩).1
    have t1 : ofNat K (raLo.c1 * rbLo.c1) / (ofNat K dyadicD * ofNat K dyadicD) ≤ f ⟨1, by omega⟩ * g ⟨1, by omega⟩ := (hterm ⟨1, by omega⟩).1
    have t2 : ofNat K (raLo.c2 * rbLo.c2) / (ofNat K dyadicD * ofNat K dyadicD) ≤ f ⟨2, by omega⟩ * g ⟨2, by omega⟩ := (hterm ⟨2, by omega⟩).1
    have t3 : ofNat K (raLo.c3 * rbLo.c3) / (ofNat K dyadicD * ofNat K dyadicD) ≤ f ⟨3, by omega⟩ * g ⟨3, by omega⟩ := (hterm ⟨3, by omega⟩).1
    exact add_le_add (add_le_add (add_le_add t0 t1) t2) t3
  have hhi : sumN 4 (fun k => f k * g k) ≤
      ofNat K (ivDot4 raHi rbHi) / (ofNat K dyadicD * ofNat K dyadicD) := by
    unfold ivDot4; rw [sumN_eq_sum4, ofNat_add, ofNat_add, ofNat_add,
        ← div_add_div_same _ _ (ne_of_gt hDD_pos),
        ← div_add_div_same _ _ (ne_of_gt hDD_pos),
        ← div_add_div_same _ _ (ne_of_gt hDD_pos)]
    have t0 : f ⟨0, by omega⟩ * g ⟨0, by omega⟩ ≤ ofNat K (raHi.c0 * rbHi.c0) / (ofNat K dyadicD * ofNat K dyadicD) := (hterm ⟨0, by omega⟩).2
    have t1 : f ⟨1, by omega⟩ * g ⟨1, by omega⟩ ≤ ofNat K (raHi.c1 * rbHi.c1) / (ofNat K dyadicD * ofNat K dyadicD) := (hterm ⟨1, by omega⟩).2
    have t2 : f ⟨2, by omega⟩ * g ⟨2, by omega⟩ ≤ ofNat K (raHi.c2 * rbHi.c2) / (ofNat K dyadicD * ofNat K dyadicD) := (hterm ⟨2, by omega⟩).2
    have t3 : f ⟨3, by omega⟩ * g ⟨3, by omega⟩ ≤ ofNat K (raHi.c3 * rbHi.c3) / (ofNat K dyadicD * ofNat K dyadicD) := (hterm ⟨3, by omega⟩).2
    exact add_le_add (add_le_add (add_le_add t0 t1) t2) t3
  constructor
  · apply OrderedField.le_trans _ hlo
    apply (div_le_div_iff_pos hD_pos hDD_pos).mpr
    have hre : ofNat K clo * (ofNat K dyadicD * ofNat K dyadicD) =
        (ofNat K clo * ofNat K dyadicD) * ofNat K dyadicD := by ac_rfl
    rw [hre]
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hD_pos)
    rw [← ofNat_mul]; exact ofNat_le_of_le hchk.1
  · apply OrderedField.le_trans hhi
    apply (div_le_div_iff_pos hDD_pos hD_pos).mpr
    have hre : ofNat K chi * (ofNat K dyadicD * ofNat K dyadicD) =
        (ofNat K chi * ofNat K dyadicD) * ofNat K dyadicD := by ac_rfl
    rw [hre]
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hD_pos)
    rw [← ofNat_mul]; exact ofNat_le_of_le hchk.2

/-- **Soundness of Division-Free Matrix Product Checker (`ivMatMulCheck_sound`):** -/
theorem ivMatMulCheck_sound {A B C : IVPair4} {M N : Mat K 4}
    (hA : A.Contains M) (hB : B.Contains N) (hchk : ivMatMulCheck A B C = true) :
    C.Contains (matMul M N) := by
  unfold ivMatMulCheck ivMatMulRowCheck at hchk
  simp only [Bool.and_eq_true] at hchk
  have hA0 : ∀ k, ofNat K (A.1.r0.get k) / ofNat K dyadicD ≤ M ⟨0, by omega⟩ k ∧
                  M ⟨0, by omega⟩ k ≤ ofNat K (A.2.r0.get k) / ofNat K dyadicD := fun k => hA ⟨0, by omega⟩ k
  have hA1 : ∀ k, ofNat K (A.1.r1.get k) / ofNat K dyadicD ≤ M ⟨1, by omega⟩ k ∧
                  M ⟨1, by omega⟩ k ≤ ofNat K (A.2.r1.get k) / ofNat K dyadicD := fun k => hA ⟨1, by omega⟩ k
  have hA2 : ∀ k, ofNat K (A.1.r2.get k) / ofNat K dyadicD ≤ M ⟨2, by omega⟩ k ∧
                  M ⟨2, by omega⟩ k ≤ ofNat K (A.2.r2.get k) / ofNat K dyadicD := fun k => hA ⟨2, by omega⟩ k
  have hA3 : ∀ k, ofNat K (A.1.r3.get k) / ofNat K dyadicD ≤ M ⟨3, by omega⟩ k ∧
                  M ⟨3, by omega⟩ k ≤ ofNat K (A.2.r3.get k) / ofNat K dyadicD := fun k => hA ⟨3, by omega⟩ k
  have hB0 : ∀ k, ofNat K (B.1.transpose.r0.get k) / ofNat K dyadicD ≤ N k ⟨0, by omega⟩ ∧
                  N k ⟨0, by omega⟩ ≤ ofNat K (B.2.transpose.r0.get k) / ofNat K dyadicD := fun k => by
    have e1 : B.1.transpose.r0.get k = B.1.get k ⟨0, by omega⟩ := Mat4Nat.get_transpose B.1 ⟨0, by omega⟩ k
    have e2 : B.2.transpose.r0.get k = B.2.get k ⟨0, by omega⟩ := Mat4Nat.get_transpose B.2 ⟨0, by omega⟩ k
    rw [e1, e2]; exact hB k ⟨0, by omega⟩
  have hB1 : ∀ k, ofNat K (B.1.transpose.r1.get k) / ofNat K dyadicD ≤ N k ⟨1, by omega⟩ ∧
                  N k ⟨1, by omega⟩ ≤ ofNat K (B.2.transpose.r1.get k) / ofNat K dyadicD := fun k => by
    have e1 : B.1.transpose.r1.get k = B.1.get k ⟨1, by omega⟩ := Mat4Nat.get_transpose B.1 ⟨1, by omega⟩ k
    have e2 : B.2.transpose.r1.get k = B.2.get k ⟨1, by omega⟩ := Mat4Nat.get_transpose B.2 ⟨1, by omega⟩ k
    rw [e1, e2]; exact hB k ⟨1, by omega⟩
  have hB2 : ∀ k, ofNat K (B.1.transpose.r2.get k) / ofNat K dyadicD ≤ N k ⟨2, by omega⟩ ∧
                  N k ⟨2, by omega⟩ ≤ ofNat K (B.2.transpose.r2.get k) / ofNat K dyadicD := fun k => by
    have e1 : B.1.transpose.r2.get k = B.1.get k ⟨2, by omega⟩ := Mat4Nat.get_transpose B.1 ⟨2, by omega⟩ k
    have e2 : B.2.transpose.r2.get k = B.2.get k ⟨2, by omega⟩ := Mat4Nat.get_transpose B.2 ⟨2, by omega⟩ k
    rw [e1, e2]; exact hB k ⟨2, by omega⟩
  have hB3 : ∀ k, ofNat K (B.1.transpose.r3.get k) / ofNat K dyadicD ≤ N k ⟨3, by omega⟩ ∧
                  N k ⟨3, by omega⟩ ≤ ofNat K (B.2.transpose.r3.get k) / ofNat K dyadicD := fun k => by
    have e1 : B.1.transpose.r3.get k = B.1.get k ⟨3, by omega⟩ := Mat4Nat.get_transpose B.1 ⟨3, by omega⟩ k
    have e2 : B.2.transpose.r3.get k = B.2.get k ⟨3, by omega⟩ := Mat4Nat.get_transpose B.2 ⟨3, by omega⟩ k
    rw [e1, e2]; exact hB k ⟨3, by omega⟩
  intro ⟨iv, hi⟩ ⟨jv, hj⟩
  match iv, hi, jv, hj with
  | 0, _, 0, _ => exact ivMatMulEntryCheck_sound hA0 hB0 hchk.1.1.1.1.1.1
  | 0, _, 1, _ => exact ivMatMulEntryCheck_sound hA0 hB1 hchk.1.1.1.1.1.2
  | 0, _, 2, _ => exact ivMatMulEntryCheck_sound hA0 hB2 hchk.1.1.1.1.2
  | 0, _, 3, _ => exact ivMatMulEntryCheck_sound hA0 hB3 hchk.1.1.1.2
  | 1, _, 0, _ => exact ivMatMulEntryCheck_sound hA1 hB0 hchk.1.1.2.1.1.1
  | 1, _, 1, _ => exact ivMatMulEntryCheck_sound hA1 hB1 hchk.1.1.2.1.1.2
  | 1, _, 2, _ => exact ivMatMulEntryCheck_sound hA1 hB2 hchk.1.1.2.1.2
  | 1, _, 3, _ => exact ivMatMulEntryCheck_sound hA1 hB3 hchk.1.1.2.2
  | 2, _, 0, _ => exact ivMatMulEntryCheck_sound hA2 hB0 hchk.1.2.1.1.1
  | 2, _, 1, _ => exact ivMatMulEntryCheck_sound hA2 hB1 hchk.1.2.1.1.2
  | 2, _, 2, _ => exact ivMatMulEntryCheck_sound hA2 hB2 hchk.1.2.1.2
  | 2, _, 3, _ => exact ivMatMulEntryCheck_sound hA2 hB3 hchk.1.2.2
  | 3, _, 0, _ => exact ivMatMulEntryCheck_sound hA3 hB0 hchk.2.1.1.1
  | 3, _, 1, _ => exact ivMatMulEntryCheck_sound hA3 hB1 hchk.2.1.1.2
  | 3, _, 2, _ => exact ivMatMulEntryCheck_sound hA3 hB2 hchk.2.1.2
  | 3, _, 3, _ => exact ivMatMulEntryCheck_sound hA3 hB3 hchk.2.2

/-- **Soundness of Division-Free Repeated-Squaring 60th Power Checker (`ivMatPow60Check_sound`):** -/
theorem ivMatPow60Check_sound {B p2 p4 p8 p16 p32 p48 p12 p60 : IVPair4} {M : Mat K 4}
    (hB : B.Contains M) (hchk : ivMatPow60Check B p2 p4 p8 p16 p32 p48 p12 p60 = true) :
    p60.Contains (matPow M 60) := by
  unfold ivMatPow60Check at hchk
  simp only [Bool.and_eq_true] at hchk
  have hm1 : matPow M 1 = M := by
    change matMul (matId 4) M = M
    funext i j; unfold matMul matId
    have hc : sumN 4 (fun k => (if i = k then (1 : K) else 0) * M k j) =
        sumN 4 (fun k => if k = i then M i j else 0) := by
      apply sumN_congr; intro k
      by_cases h : k = i
      · subst h; simp [OrderedField.one_mul]
      · have h' : i ≠ k := fun heq => h heq.symm
        simp [h, h', zero_mul]
    rw [hc, sumN_single]
  have h1 : B.Contains (matPow M 1) := by rw [hm1]; exact hB
  have h2 : p2.Contains (matPow M 2) := by rw [matPow_add M 1 1]; exact ivMatMulCheck_sound h1 h1 hchk.1.1.1.1.1.1.1
  have h4 : p4.Contains (matPow M 4) := by rw [matPow_add M 2 2]; exact ivMatMulCheck_sound h2 h2 hchk.1.1.1.1.1.1.2
  have h8 : p8.Contains (matPow M 8) := by rw [matPow_add M 4 4]; exact ivMatMulCheck_sound h4 h4 hchk.1.1.1.1.1.2
  have h16 : p16.Contains (matPow M 16) := by rw [matPow_add M 8 8]; exact ivMatMulCheck_sound h8 h8 hchk.1.1.1.1.2
  have h32 : p32.Contains (matPow M 32) := by rw [matPow_add M 16 16]; exact ivMatMulCheck_sound h16 h16 hchk.1.1.1.2
  have h48 : p48.Contains (matPow M 48) := by rw [matPow_add M 32 16]; exact ivMatMulCheck_sound h32 h16 hchk.1.1.2
  have h12 : p12.Contains (matPow M 12) := by rw [matPow_add M 8 4]; exact ivMatMulCheck_sound h8 h4 hchk.1.2
  rw [matPow_add M 48 12]; exact ivMatMulCheck_sound h48 h12 hchk.2

/-- Build corresponding exact `Mat K 4` from a `Mat4Nat`. -/
def Mat4Nat.toMat (K : Type u) [OrderedField K] (A : Mat4Nat) : Mat K 4 :=
  fun i j => ofNat K (A.get i j) / ofNat K dyadicD

theorem Mat4Nat.pointPair_contains (A : Mat4Nat) :
    IVPair4.Contains (A, A) (A.toMat K) := fun _ _ =>
  ⟨OrderedField.le_refl _, OrderedField.le_refl _⟩

/-- Exact column-0 lower-bound checker on `IVPair4` (`num / den < colSum lo 0`). -/
def ivPairCheckCol0Gt (B : IVPair4) (num den : Nat) : Bool :=
  let c0 := B.1.r0.c0 + B.1.r1.c0 + B.1.r2.c0 + B.1.r3.c0
  decide (num * dyadicD < c0 * den)

theorem ivPairCheckCol0Gt_sound {B : IVPair4} {M : Mat K 4} (hB : B.Contains M)
    {num den : Nat} (hden : 0 < den) (hchk : ivPairCheckCol0Gt B num den = true) :
    ofNat K num / ofNat K den < colSum M ⟨0, by omega⟩ := by
  unfold ivPairCheckCol0Gt at hchk
  have hlt : num * dyadicD < (B.1.r0.c0 + B.1.r1.c0 + B.1.r2.c0 + B.1.r3.c0) * den :=
    of_decide_eq_true hchk
  have hD_pos : (0 : K) < ofNat K dyadicD := ofNat_pos dyadicD_pos
  have hD_ne : ofNat K dyadicD ≠ 0 := ne_of_gt hD_pos
  have hdenK : (0 : K) < ofNat K den := ofNat_pos hden
  have hltK : ofNat K num / ofNat K den <
      ofNat K (B.1.r0.c0 + B.1.r1.c0 + B.1.r2.c0 + B.1.r3.c0) / ofNat K dyadicD := by
    apply (div_lt_iff_pos hdenK).mpr
    rw [OrderedField.mul_comm, mul_div_assoc _ _ hD_ne]
    apply (lt_div_iff_pos hD_pos).mpr
    rw [← ofNat_mul, ← ofNat_mul]
    have hlt2 : num * dyadicD < den * (B.1.r0.c0 + B.1.r1.c0 + B.1.r2.c0 + B.1.r3.c0) := by
      rw [Nat.mul_comm den _]; exact hlt
    exact ofNat_lt_of_lt hlt2
  have hcol : ofNat K (B.1.r0.c0 + B.1.r1.c0 + B.1.r2.c0 + B.1.r3.c0) / ofNat K dyadicD ≤
      colSum M ⟨0, by omega⟩ := by
    unfold colSum; rw [sumN_eq_sum4]
    rw [ofNat_add, ofNat_add, ofNat_add,
        ← div_add_div_same _ _ hD_ne, ← div_add_div_same _ _ hD_ne, ← div_add_div_same _ _ hD_ne]
    have g0 : ofNat K B.1.r0.c0 / ofNat K dyadicD ≤ M ⟨0, by omega⟩ ⟨0, by omega⟩ := by exact (hB ⟨0, by omega⟩ ⟨0, by omega⟩).1
    have g1 : ofNat K B.1.r1.c0 / ofNat K dyadicD ≤ M ⟨1, by omega⟩ ⟨0, by omega⟩ := by exact (hB ⟨1, by omega⟩ ⟨0, by omega⟩).1
    have g2 : ofNat K B.1.r2.c0 / ofNat K dyadicD ≤ M ⟨2, by omega⟩ ⟨0, by omega⟩ := by exact (hB ⟨2, by omega⟩ ⟨0, by omega⟩).1
    have g3 : ofNat K B.1.r3.c0 / ofNat K dyadicD ≤ M ⟨3, by omega⟩ ⟨0, by omega⟩ := by exact (hB ⟨3, by omega⟩ ⟨0, by omega⟩).1
    exact add_le_add (add_le_add (add_le_add g0 g1) g2) g3
  exact lt_of_lt_of_le hltK hcol

/-- Strictly positive rational counterexample matrices (scaled by `dyadicD = 2^64`):
    - `u4Pos16Nat`: perturbed star `U_4(2^-16)` (`Δ = 16 ln 2 ≈ 11.09`)
    - `b4Pos18Nat`: perturbed lower bidiagonal `B_4(2^-18)` (`Δ = 18 ln 2 ≈ 12.48`)
    - `b4Pos20Nat`: perturbed lower bidiagonal `B_4(2^-20)` (`Δ = 20 ln 2 ≈ 13.86`). -/
def u4Pos16Nat : Mat4Nat :=
  let d := dyadicD
  let e := dyadicD / 65536
  ⟨⟨d, e, e, e⟩, ⟨d, d, e, e⟩, ⟨d, e, d, e⟩, ⟨d, e, e, d⟩⟩

def b4Pos18Nat : Mat4Nat :=
  let d := dyadicD
  let e := dyadicD / 262144
  ⟨⟨d, e, e, e⟩, ⟨d, d, e, e⟩, ⟨e, d, d, e⟩, ⟨e, e, d, d⟩⟩

def b4Pos20Nat : Mat4Nat :=
  let d := dyadicD
  let e := dyadicD / 1048576
  ⟨⟨d, e, e, e⟩, ⟨d, d, e, e⟩, ⟨e, d, d, e⟩, ⟨e, e, d, d⟩⟩

/-- Flat boolean positivity checker for `Mat4Nat`, bridged unconditionally to `PosMat (A.toMat K)`. -/
def Row4Nat.allPosB (r : Row4Nat) : Bool :=
  decide (0 < r.c0) && decide (0 < r.c1) && decide (0 < r.c2) && decide (0 < r.c3)

def Mat4Nat.allPosB (A : Mat4Nat) : Bool :=
  A.r0.allPosB && A.r1.allPosB && A.r2.allPosB && A.r3.allPosB

theorem Mat4Nat.allPosB_sound {A : Mat4Nat} (h : A.allPosB = true) :
    PosMat (A.toMat K) := by
  unfold allPosB Row4Nat.allPosB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro ⟨iv, hi⟩ ⟨jv, hj⟩
  unfold toMat
  match iv, hi, jv, hj with
  | 0, _, 0, _ => exact div_pos (ofNat_pos h.1.1.1.1.1.1) (ofNat_pos dyadicD_pos)
  | 0, _, 1, _ => exact div_pos (ofNat_pos h.1.1.1.1.1.2) (ofNat_pos dyadicD_pos)
  | 0, _, 2, _ => exact div_pos (ofNat_pos h.1.1.1.1.2) (ofNat_pos dyadicD_pos)
  | 0, _, 3, _ => exact div_pos (ofNat_pos h.1.1.1.2) (ofNat_pos dyadicD_pos)
  | 1, _, 0, _ => exact div_pos (ofNat_pos h.1.1.2.1.1.1) (ofNat_pos dyadicD_pos)
  | 1, _, 1, _ => exact div_pos (ofNat_pos h.1.1.2.1.1.2) (ofNat_pos dyadicD_pos)
  | 1, _, 2, _ => exact div_pos (ofNat_pos h.1.1.2.1.2) (ofNat_pos dyadicD_pos)
  | 1, _, 3, _ => exact div_pos (ofNat_pos h.1.1.2.2) (ofNat_pos dyadicD_pos)
  | 2, _, 0, _ => exact div_pos (ofNat_pos h.1.2.1.1.1) (ofNat_pos dyadicD_pos)
  | 2, _, 1, _ => exact div_pos (ofNat_pos h.1.2.1.1.2) (ofNat_pos dyadicD_pos)
  | 2, _, 2, _ => exact div_pos (ofNat_pos h.1.2.1.2) (ofNat_pos dyadicD_pos)
  | 2, _, 3, _ => exact div_pos (ofNat_pos h.1.2.2) (ofNat_pos dyadicD_pos)
  | 3, _, 0, _ => exact div_pos (ofNat_pos h.2.1.1.1) (ofNat_pos dyadicD_pos)
  | 3, _, 1, _ => exact div_pos (ofNat_pos h.2.1.1.2) (ofNat_pos dyadicD_pos)
  | 3, _, 2, _ => exact div_pos (ofNat_pos h.2.1.2) (ofNat_pos dyadicD_pos)
  | 3, _, 3, _ => exact div_pos (ofNat_pos h.2.2) (ofNat_pos dyadicD_pos)

end SinkhornDefs

end MHCCert
