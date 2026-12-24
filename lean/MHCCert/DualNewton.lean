import MHCCert.BirkhoffNorms

/-!
# Exact 3x3 Dual-Newton–Sinkhorn Positive Definiteness & Branchless Cramer Solver

100% pure-kernel Lean 4.37.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Proves unconditionally over ANY `OrderedField K`:
1. Exact 24-square identity for the gauge-reduced `3 × 3` dual-Sinkhorn Hessian `H(P)`:
   for EVERY column-stochastic `4 × 4` matrix `P` and EVERY `x = (x₀, x₁, x₂) ∈ K³` (with `x₃ = 0`),
     `xᵀ H(P) x = ∑_{j=0}^{3} ∑_{0 ≤ a < b ≤ 3} P_{aj} P_{bj} (x_a - x_b)²`.
2. Strict positive definiteness (`xᵀ H(P) x > 0` for all `x ≠ 0`) for EVERY strictly positive
   column-stochastic `4 × 4` matrix `P`, and for `H(P) + λ I₃` under any `λ > 0` even when `P`
   is merely nonnegative.
3. Pure-algebraic `3 × 3` symmetric Sylvester criterion (`sym3_det_pos_of_strict_pd`):
   every strictly positive definite symmetric `3 × 3` matrix over `K` has strictly positive
   leading principal minors and `det > 0`.
4. Exact algebraic correctness of our closed-form branchless `3 × 3` Cramer solver
   (`cramer3_solves_exact`) and unconditional strict dual descent (`cramer3_newton_strict_descent`:
   `gᵀ Δu < 0` for every non-stationary iterate `g ≠ 0`).
-/

namespace MHCCert

section DualNewton3

variable {K : Type u} [OrderedField K]

/-- Symmetric `3 × 3` matrix stored by its 6 upper-triangular entries `(h00, h01, h02, h11, h12, h22)`. -/
structure Sym3 (K : Type u) where
  h00 : K
  h01 : K
  h02 : K
  h11 : K
  h12 : K
  h22 : K

/-- Quadratic form `xᵀ H x` for `Sym3 K` and `(x0, x1, x2) ∈ K³`. -/
def quadForm3 (H : Sym3 K) (x0 x1 x2 : K) : K :=
  H.h00 * (x0 * x0) + H.h11 * (x1 * x1) + H.h22 * (x2 * x2)
    + (1 + 1) * (H.h01 * (x0 * x1) + H.h02 * (x0 * x2) + H.h12 * (x1 * x2))

/-- Matrix-vector product `H * v` for `Sym3 K`. -/
def sym3MulVec (H : Sym3 K) (v0 v1 v2 : K) : K × K × K :=
  (H.h00 * v0 + H.h01 * v1 + H.h02 * v2,
   H.h01 * v0 + H.h11 * v1 + H.h12 * v2,
   H.h02 * v0 + H.h12 * v1 + H.h22 * v2)

/-- Dot product in `K³`. -/
def dot3 (a0 a1 a2 b0 b1 b2 : K) : K :=
  a0 * b0 + a1 * b1 + a2 * b2

/-- Exact cofactor determinant `det(H)` of a symmetric `3 × 3` matrix. -/
def sym3Det (H : Sym3 K) : K :=
  let c00 := H.h11 * H.h22 - H.h12 * H.h12
  let c01 := H.h02 * H.h12 - H.h01 * H.h22
  let c02 := H.h01 * H.h12 - H.h02 * H.h11
  H.h00 * c00 + H.h01 * c01 + H.h02 * c02

/-- Closed-form branchless `3 × 3` Cramer solver returning `H⁻¹ b`. -/
def cramer3 (H : Sym3 K) (b0 b1 b2 : K) : K × K × K :=
  let c00 := H.h11 * H.h22 - H.h12 * H.h12
  let c01 := H.h02 * H.h12 - H.h01 * H.h22
  let c02 := H.h01 * H.h12 - H.h02 * H.h11
  let c11 := H.h00 * H.h22 - H.h02 * H.h02
  let c12 := H.h01 * H.h02 - H.h00 * H.h12
  let c22 := H.h00 * H.h11 - H.h01 * H.h01
  let d := sym3Det H
  ((c00 * b0 + c01 * b1 + c02 * b2) / d,
   (c01 * b0 + c11 * b1 + c12 * b2) / d,
   (c02 * b0 + c12 * b1 + c22 * b2) / d)

/-- Exact variance identity for a single column `p = (p0, p1, p2, p3)` with `p0 + p1 + p2 + p3 = 1`
    and `x3 = 0`:
    `p0*x0² + p1*x1² + p2*x2² - (p0*x0 + p1*x1 + p2*x2)²`
    `= p0*p1*(x0-x1)² + p0*p2*(x0-x2)² + p1*p2*(x1-x2)² + p0*p3*x0² + p1*p3*x1² + p2*p3*x2²`. -/
theorem col_variance_eq_6_squares {p0 p1 p2 p3 x0 x1 x2 : K}
    (hsum : p0 + p1 + p2 + p3 = 1) :
    (p0 - p0 * p0) * (x0 * x0) + (p1 - p1 * p1) * (x1 * x1) + (p2 - p2 * p2) * (x2 * x2)
      + (1 + 1) * (-(p0 * p1) * (x0 * x1) + -(p0 * p2) * (x0 * x2) + -(p1 * p2) * (x1 * x2)) =
    p0 * p1 * ((x0 - x1) * (x0 - x1)) + p0 * p2 * ((x0 - x2) * (x0 - x2))
      + p1 * p2 * ((x1 - x2) * (x1 - x2))
      + p0 * p3 * (x0 * x0) + p1 * p3 * (x1 * x1) + p2 * p3 * (x2 * x2) := by
  have hp0 : p0 - p0 * p0 = p0 * p1 + p0 * p2 + p0 * p3 := by
    have h1 : p0 - p0 * p0 = p0 * (p0 + p1 + p2 + p3) - p0 * p0 := by rw [hsum, mul_one]
    rw [h1]
    simp only [OrderedField.left_distrib, OrderedField.sub_eq_add_neg]
    have hcancel : (p0 * p0 + p0 * p1 + p0 * p2 + p0 * p3) + -(p0 * p0) =
        p0 * p1 + p0 * p2 + p0 * p3 := by
      have : (p0 * p0 + p0 * p1 + p0 * p2 + p0 * p3) + -(p0 * p0) =
          (p0 * p0 + -(p0 * p0)) + (p0 * p1 + p0 * p2 + p0 * p3) := by ac_rfl
      rw [this, OrderedField.add_neg_cancel, OrderedField.zero_add]
    exact hcancel
  have hp1 : p1 - p1 * p1 = p0 * p1 + p1 * p2 + p1 * p3 := by
    have h1 : p1 - p1 * p1 = p1 * (p0 + p1 + p2 + p3) - p1 * p1 := by rw [hsum, mul_one]
    rw [h1]
    simp only [OrderedField.left_distrib, OrderedField.sub_eq_add_neg]
    have hcancel : (p1 * p0 + p1 * p1 + p1 * p2 + p1 * p3) + -(p1 * p1) =
        p0 * p1 + p1 * p2 + p1 * p3 := by
      have : (p1 * p0 + p1 * p1 + p1 * p2 + p1 * p3) + -(p1 * p1) =
          (p1 * p1 + -(p1 * p1)) + (p0 * p1 + p1 * p2 + p1 * p3) := by ac_rfl
      rw [this, OrderedField.add_neg_cancel, OrderedField.zero_add]
    exact hcancel
  have hp2 : p2 - p2 * p2 = p0 * p2 + p1 * p2 + p2 * p3 := by
    have h1 : p2 - p2 * p2 = p2 * (p0 + p1 + p2 + p3) - p2 * p2 := by rw [hsum, mul_one]
    rw [h1]
    simp only [OrderedField.left_distrib, OrderedField.sub_eq_add_neg]
    have hcancel : (p2 * p0 + p2 * p1 + p2 * p2 + p2 * p3) + -(p2 * p2) =
        p0 * p2 + p1 * p2 + p2 * p3 := by
      have : (p2 * p0 + p2 * p1 + p2 * p2 + p2 * p3) + -(p2 * p2) =
          (p2 * p2 + -(p2 * p2)) + (p0 * p2 + p1 * p2 + p2 * p3) := by ac_rfl
      rw [this, OrderedField.add_neg_cancel, OrderedField.zero_add]
    exact hcancel
  have hsq : ∀ a b : K, (a - b) * (a - b) = a * a + b * b + -(a * b) + -(a * b) := by
    intro a b
    rw [left_distrib_sub, right_distrib_sub, right_distrib_sub]
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
    have hc : b * a = a * b := OrderedField.mul_comm b a
    rw [hc]; ac_rfl
  rw [hp0, hp1, hp2, hsq x0 x1, hsq x0 x2, hsq x1 x2]
  simp only [right_distrib, OrderedField.left_distrib, mul_neg, neg_mul, neg_add, OrderedField.one_mul]
  ac_rfl

/-- Gauge-reduced `3 × 3` dual-Sinkhorn Hessian `H(P)` for a `4 × 4` matrix `P`
    (with gauge `u₃ = 0`): `H_{ab} = δ_{ab} (∑_j P_{aj}) - ∑_j P_{aj} P_{bj}`. -/
def dualHess3 (P : Mat K 4) : Sym3 K :=
  let i0 : Fin 4 := ⟨0, by omega⟩
  let i1 : Fin 4 := ⟨1, by omega⟩
  let i2 : Fin 4 := ⟨2, by omega⟩
  { h00 := sumN 4 (fun j => P i0 j - P i0 j * P i0 j)
    h01 := sumN 4 (fun j => -(P i0 j * P i1 j))
    h02 := sumN 4 (fun j => -(P i0 j * P i2 j))
    h11 := sumN 4 (fun j => P i1 j - P i1 j * P i1 j)
    h12 := sumN 4 (fun j => -(P i1 j * P i2 j))
    h22 := sumN 4 (fun j => P i2 j - P i2 j * P i2 j) }

/-- Levenberg–Marquardt damped `3 × 3` dual-Sinkhorn Hessian `H(P) + λ I₃`. -/
def dampedHess3 (P : Mat K 4) (lam : K) : Sym3 K :=
  let H := dualHess3 P
  { h00 := H.h00 + lam, h01 := H.h01, h02 := H.h02,
    h11 := H.h11 + lam, h12 := H.h12, h22 := H.h22 + lam }

/-- Sum of the 6 nonnegative weighted squares for column `j` of `P`. -/
def colQuad6 (P : Mat K 4) (x0 x1 x2 : K) (j : Fin 4) : K :=
  let p0 := P ⟨0, by omega⟩ j
  let p1 := P ⟨1, by omega⟩ j
  let p2 := P ⟨2, by omega⟩ j
  let p3 := P ⟨3, by omega⟩ j
  p0 * p1 * ((x0 - x1) * (x0 - x1)) + p0 * p2 * ((x0 - x2) * (x0 - x2))
    + p1 * p2 * ((x1 - x2) * (x1 - x2))
    + p0 * p3 * (x0 * x0) + p1 * p3 * (x1 * x1) + p2 * p3 * (x2 * x2)

/-- **Exact 24-Square Quadratic Form Theorem for the `3 × 3` Dual-Sinkhorn Hessian:**
    For EVERY column-stochastic `4 × 4` matrix `P` and EVERY `(x0, x1, x2) ∈ K³`,
    `xᵀ H(P) x = ∑_{j=0}^{3} colQuad6 P x0 x1 x2 j` (a sum of 24 nonnegative squares). -/
theorem dualHess3_quadForm_eq_24_squares {P : Mat K 4} (hP : ColStochastic P) (x0 x1 x2 : K) :
    quadForm3 (dualHess3 P) x0 x1 x2 = sumN 4 (colQuad6 P x0 x1 x2) := by
  unfold quadForm3 dualHess3
  simp only []
  rw [← sumN_mul_right _ (x0 * x0), ← sumN_mul_right _ (x1 * x1), ← sumN_mul_right _ (x2 * x2),
      ← sumN_mul_right _ (x0 * x1), ← sumN_mul_right _ (x0 * x2), ← sumN_mul_right _ (x1 * x2),
      ← sumN_add, ← sumN_add, ← sumN_add, ← sumN_add, ← sumN_mul_left (1 + 1), ← sumN_add]
  apply sumN_congr; intro j
  have hcol : P ⟨0, by omega⟩ j + P ⟨1, by omega⟩ j + P ⟨2, by omega⟩ j + P ⟨3, by omega⟩ j = 1 := by
    have h := hP.2 j
    unfold colSum at h
    rw [sumN_eq_sum4] at h
    exact h
  exact col_variance_eq_6_squares hcol

theorem colQuad6_nonneg {P : Mat K 4} (hP : NonnegMat P) (x0 x1 x2 : K) (j : Fin 4) :
    0 ≤ colQuad6 P x0 x1 x2 j := by
  unfold colQuad6
  have term_nn : ∀ (a b c : K), 0 ≤ a → 0 ≤ b → 0 ≤ a * b * (c * c) := fun a b c ha hb =>
    OrderedField.mul_nonneg (OrderedField.mul_nonneg ha hb) (sq_nonneg c)
  exact add_nonneg
    (add_nonneg
      (add_nonneg
        (add_nonneg
          (add_nonneg
            (term_nn _ _ _ (hP ⟨0, by omega⟩ j) (hP ⟨1, by omega⟩ j))
            (term_nn _ _ _ (hP ⟨0, by omega⟩ j) (hP ⟨2, by omega⟩ j)))
          (term_nn _ _ _ (hP ⟨1, by omega⟩ j) (hP ⟨2, by omega⟩ j)))
        (term_nn _ _ _ (hP ⟨0, by omega⟩ j) (hP ⟨3, by omega⟩ j)))
      (term_nn _ _ _ (hP ⟨1, by omega⟩ j) (hP ⟨3, by omega⟩ j)))
    (term_nn _ _ _ (hP ⟨2, by omega⟩ j) (hP ⟨3, by omega⟩ j))

/-- Positive semi-definiteness of `H(P)` for any nonnegative column-stochastic `4 × 4` matrix `P`. -/
theorem dualHess3_psd {P : Mat K 4} (hP : ColStochastic P) (x0 x1 x2 : K) :
    0 ≤ quadForm3 (dualHess3 P) x0 x1 x2 := by
  rw [dualHess3_quadForm_eq_24_squares hP]
  exact sumN_nonneg (colQuad6_nonneg hP.1 x0 x1 x2)

private theorem pos_add_nonneg {a b : K} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := OrderedField.add_le_add_left hb a
  rw [add_zero] at h
  exact lt_of_lt_of_le ha h

private theorem nonneg_add_pos {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [OrderedField.add_comm]
  exact pos_add_nonneg hb ha

/-- **Unconditional Strict Positive Definiteness of `H(P)`:**
    For EVERY strictly positive column-stochastic `4 × 4` matrix `P` and EVERY nonzero `(x0, x1, x2) ≠ 0`,
    `xᵀ H(P) x > 0`. -/
theorem dualHess3_strict_pd {P : Mat K 4} (hP : ColStochastic P) (hpos : PosMat P)
    {x0 x1 x2 : K} (hne : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0) :
    0 < quadForm3 (dualHess3 P) x0 x1 x2 := by
  rw [dualHess3_quadForm_eq_24_squares hP]
  apply sumN_pos_of_nonneg_of_pos (colQuad6_nonneg hP.1 x0 x1 x2) ⟨0, by omega⟩
  unfold colQuad6
  let j0 : Fin 4 := ⟨0, by omega⟩
  have term_nn : ∀ (a b c : K), 0 ≤ a → 0 ≤ b → 0 ≤ a * b * (c * c) := fun a b c ha hb =>
    OrderedField.mul_nonneg (OrderedField.mul_nonneg ha hb) (sq_nonneg c)
  have t01 := term_nn _ _ (x0 - x1) (hP.1 ⟨0, by omega⟩ j0) (hP.1 ⟨1, by omega⟩ j0)
  have t02 := term_nn _ _ (x0 - x2) (hP.1 ⟨0, by omega⟩ j0) (hP.1 ⟨2, by omega⟩ j0)
  have t12 := term_nn _ _ (x1 - x2) (hP.1 ⟨1, by omega⟩ j0) (hP.1 ⟨2, by omega⟩ j0)
  have t03 := term_nn _ _ x0 (hP.1 ⟨0, by omega⟩ j0) (hP.1 ⟨3, by omega⟩ j0)
  have t13 := term_nn _ _ x1 (hP.1 ⟨1, by omega⟩ j0) (hP.1 ⟨3, by omega⟩ j0)
  have t23 := term_nn _ _ x2 (hP.1 ⟨2, by omega⟩ j0) (hP.1 ⟨3, by omega⟩ j0)
  have h123 : 0 ≤ P ⟨0, by omega⟩ j0 * P ⟨1, by omega⟩ j0 * ((x0 - x1) * (x0 - x1)) +
      P ⟨0, by omega⟩ j0 * P ⟨2, by omega⟩ j0 * ((x0 - x2) * (x0 - x2)) +
      P ⟨1, by omega⟩ j0 * P ⟨2, by omega⟩ j0 * ((x1 - x2) * (x1 - x2)) :=
    add_nonneg (add_nonneg t01 t02) t12
  rcases hne with h0 | h1 | h2
  · have hp0 : 0 < P ⟨0, by omega⟩ j0 * P ⟨3, by omega⟩ j0 * (x0 * x0) :=
      OrderedField.mul_pos (OrderedField.mul_pos (hpos ⟨0, by omega⟩ j0) (hpos ⟨3, by omega⟩ j0))
        (sq_pos_of_ne_zero h0)
    exact pos_add_nonneg (pos_add_nonneg (nonneg_add_pos h123 hp0) t13) t23
  · have hp1 : 0 < P ⟨1, by omega⟩ j0 * P ⟨3, by omega⟩ j0 * (x1 * x1) :=
      OrderedField.mul_pos (OrderedField.mul_pos (hpos ⟨1, by omega⟩ j0) (hpos ⟨3, by omega⟩ j0))
        (sq_pos_of_ne_zero h1)
    exact pos_add_nonneg (nonneg_add_pos (add_nonneg h123 t03) hp1) t23
  · have hp2 : 0 < P ⟨2, by omega⟩ j0 * P ⟨3, by omega⟩ j0 * (x2 * x2) :=
      OrderedField.mul_pos (OrderedField.mul_pos (hpos ⟨2, by omega⟩ j0) (hpos ⟨3, by omega⟩ j0))
        (sq_pos_of_ne_zero h2)
    exact nonneg_add_pos (add_nonneg (add_nonneg h123 t03) t13) hp2

/-- **Unconditional Strict Positive Definiteness of Damped Hessian `H(P) + λ I₃` (`λ > 0`):**
    Holds even when `P` is merely nonnegative (e.g., after underflow or on boundary faces!). -/
theorem dampedHess3_strict_pd {P : Mat K 4} (hP : ColStochastic P) {lam : K} (hlam : 0 < lam)
    {x0 x1 x2 : K} (hne : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0) :
    0 < quadForm3 (dampedHess3 P lam) x0 x1 x2 := by
  have hsplit : quadForm3 (dampedHess3 P lam) x0 x1 x2 =
      quadForm3 (dualHess3 P) x0 x1 x2 + lam * (x0 * x0 + x1 * x1 + x2 * x2) := by
    unfold quadForm3 dampedHess3
    simp only [right_distrib, OrderedField.left_distrib]
    ac_rfl
  rw [hsplit]
  have hpsd := dualHess3_psd hP x0 x1 x2
  have hnorm_pos : 0 < x0 * x0 + x1 * x1 + x2 * x2 := by
    rcases hne with h0 | h1 | h2
    · exact lt_of_lt_of_le (sq_pos_of_ne_zero h0) (by
        have h12 := add_nonneg (sq_nonneg x1) (sq_nonneg x2)
        have := OrderedField.add_le_add_left h12 (x0 * x0)
        rw [add_zero] at this; rw [OrderedField.add_assoc]; exact this)
    · exact lt_of_lt_of_le (sq_pos_of_ne_zero h1) (by
        have h02 := add_nonneg (sq_nonneg x0) (sq_nonneg x2)
        have := OrderedField.add_le_add_left h02 (x1 * x1)
        rw [add_zero] at this
        have hre : x1 * x1 + (x0 * x0 + x2 * x2) = x0 * x0 + x1 * x1 + x2 * x2 := by ac_rfl
        rw [hre] at this; exact this)
    · exact lt_of_lt_of_le (sq_pos_of_ne_zero h2) (by
        have h01 := add_nonneg (sq_nonneg x0) (sq_nonneg x1)
        have := add_le_add_right h01 (x2 * x2)
        rw [OrderedField.zero_add] at this; exact this)
  have hreg := OrderedField.mul_pos hlam hnorm_pos
  have := add_le_add_right hpsd (lam * (x0 * x0 + x1 * x1 + x2 * x2))
  rw [OrderedField.zero_add] at this
  exact lt_of_lt_of_le hreg this

/-! ## Section 2: Pure-Algebraic 3x3 Sylvester Determinant Positivity & Cramer Exactness -/

/-- **Pure-Algebraic 3x3 Sylvester Criterion:**
    Every strictly positive definite symmetric `3 × 3` matrix over `K` has `h00 > 0`,
    `m2 = h00*h11 - h01² > 0`, and `sym3Det H > 0`. -/
theorem sym3_det_pos_of_strict_pd {H : Sym3 K}
    (hpd : ∀ x0 x1 x2 : K, (x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0) → 0 < quadForm3 H x0 x1 x2) :
    0 < H.h00 ∧ 0 < H.h00 * H.h11 - H.h01 * H.h01 ∧ 0 < sym3Det H := by
  have h00_pos : 0 < H.h00 := by
    have h1 := hpd 1 0 0 (Or.inl (ne_of_gt OrderedField.zero_lt_one))
    unfold quadForm3 at h1
    simp only [mul_zero, add_zero, mul_one] at h1
    exact h1
  have hm2_pos : 0 < H.h00 * H.h11 - H.h01 * H.h01 := by
    have h2 := hpd (-H.h01) H.h00 0 (Or.inr (Or.inl (ne_of_gt h00_pos)))
    have hq2 : quadForm3 H (-H.h01) H.h00 0 = H.h00 * (H.h00 * H.h11 - H.h01 * H.h01) := by
      unfold quadForm3
      simp only [mul_zero, add_zero, neg_mul, mul_neg, neg_neg, neg_add, right_distrib,
        OrderedField.left_distrib, OrderedField.one_mul, OrderedField.sub_eq_add_neg]
      have hc : H.h00 * (H.h01 * H.h01) + -(H.h01 * (H.h01 * H.h00)) = 0 := by
        have : H.h01 * (H.h01 * H.h00) = H.h00 * (H.h01 * H.h01) := by ac_rfl
        rw [this, OrderedField.add_neg_cancel]
      have hre : H.h00 * (H.h01 * H.h01) + H.h11 * (H.h00 * H.h00) +
          (-(H.h01 * (H.h01 * H.h00)) + -(H.h01 * (H.h01 * H.h00))) =
          (H.h00 * (H.h01 * H.h01) + -(H.h01 * (H.h01 * H.h00))) +
          (H.h00 * (H.h00 * H.h11) + -(H.h00 * (H.h01 * H.h01))) := by ac_rfl
      rw [hre, hc, OrderedField.zero_add]
    rw [hq2] at h2
    -- Since H.h00 > 0 and H.h00 * m2 > 0, m2 > 0
    have hinv := div_pos OrderedField.zero_lt_one h00_pos
    have h3 := OrderedField.mul_pos hinv h2
    rw [← OrderedField.mul_assoc,
        OrderedField.div_eq_mul_inv 1 H.h00 (ne_of_gt h00_pos), OrderedField.one_mul] at h3
    exact h3
  -- Evaluate quadratic form at cofactor vector (c02, c12, c22):
  -- H * (c02, c12, c22) = (0, 0, det H), so q(c02, c12, c22) = c22 * det H = m2 * det H!
  let c02 := H.h01 * H.h12 - H.h02 * H.h11
  let c12 := H.h01 * H.h02 - H.h00 * H.h12
  let c22 := H.h00 * H.h11 - H.h01 * H.h01
  have hdet_pos : 0 < sym3Det H := by
    have h3 := hpd c02 c12 c22 (Or.inr (Or.inr (ne_of_gt hm2_pos)))
    have hq3 : quadForm3 H c02 c12 c22 = c22 * sym3Det H := by
      -- First verify dot3 (c02, c12, c22) (H * (c02, c12, c22)) = quadForm3 H c02 c12 c22
      have hrow0 : H.h00 * c02 + H.h01 * c12 + H.h02 * c22 = 0 := by
        dsimp only [c02, c12, c22]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
        have h1 : H.h00 * (H.h01 * H.h12) + -(H.h00 * (H.h02 * H.h11)) +
            (H.h01 * (H.h01 * H.h02) + -(H.h01 * (H.h00 * H.h12))) +
            (H.h02 * (H.h00 * H.h11) + -(H.h02 * (H.h01 * H.h01))) =
            (H.h00 * (H.h01 * H.h12) + -(H.h00 * (H.h01 * H.h12))) +
            (H.h02 * (H.h00 * H.h11) + -(H.h02 * (H.h00 * H.h11))) +
            (H.h01 * (H.h01 * H.h02) + -(H.h01 * (H.h01 * H.h02))) := by
          have ea : H.h01 * (H.h00 * H.h12) = H.h00 * (H.h01 * H.h12) := by ac_rfl
          have eb : H.h00 * (H.h02 * H.h11) = H.h02 * (H.h00 * H.h11) := by ac_rfl
          have ec : H.h02 * (H.h01 * H.h01) = H.h01 * (H.h01 * H.h02) := by ac_rfl
          rw [ea, eb, ec]; ac_rfl
        rw [h1, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
            OrderedField.add_neg_cancel, add_zero, add_zero]
      have hrow1 : H.h01 * c02 + H.h11 * c12 + H.h12 * c22 = 0 := by
        dsimp only [c02, c12, c22]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
        have h1 : H.h01 * (H.h01 * H.h12) + -(H.h01 * (H.h02 * H.h11)) +
            (H.h11 * (H.h01 * H.h02) + -(H.h11 * (H.h00 * H.h12))) +
            (H.h12 * (H.h00 * H.h11) + -(H.h12 * (H.h01 * H.h01))) =
            (H.h01 * (H.h01 * H.h12) + -(H.h01 * (H.h01 * H.h12))) +
            (H.h11 * (H.h01 * H.h02) + -(H.h11 * (H.h01 * H.h02))) +
            (H.h12 * (H.h00 * H.h11) + -(H.h12 * (H.h00 * H.h11))) := by
          have ea : H.h12 * (H.h01 * H.h01) = H.h01 * (H.h01 * H.h12) := by ac_rfl
          have eb : H.h01 * (H.h02 * H.h11) = H.h11 * (H.h01 * H.h02) := by ac_rfl
          have ec : H.h11 * (H.h00 * H.h12) = H.h12 * (H.h00 * H.h11) := by ac_rfl
          rw [ea, eb, ec]; ac_rfl
        rw [h1, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
            OrderedField.add_neg_cancel, add_zero, add_zero]
      have hrow2 : H.h02 * c02 + H.h12 * c12 + H.h22 * c22 = sym3Det H := by
        unfold sym3Det
        dsimp only [c02, c12, c22]
        simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
        have ea : H.h02 * (H.h01 * H.h12) = H.h01 * (H.h02 * H.h12) := by ac_rfl
        have ec : H.h12 * (H.h01 * H.h02) = H.h02 * (H.h01 * H.h12) := by ac_rfl
        have ed : H.h12 * (H.h00 * H.h12) = H.h00 * (H.h12 * H.h12) := by ac_rfl
        have ee : H.h22 * (H.h00 * H.h11) = H.h00 * (H.h11 * H.h22) := by ac_rfl
        have ef : H.h22 * (H.h01 * H.h01) = H.h01 * (H.h01 * H.h22) := by ac_rfl
        rw [ec, ea, ed, ee, ef]; ac_rfl
      have hquad_dot : quadForm3 H c02 c12 c22 =
          c02 * (H.h00 * c02 + H.h01 * c12 + H.h02 * c22) +
          c12 * (H.h01 * c02 + H.h11 * c12 + H.h12 * c22) +
          c22 * (H.h02 * c02 + H.h12 * c12 + H.h22 * c22) := by
        unfold quadForm3
        simp only [OrderedField.left_distrib, right_distrib, OrderedField.one_mul]
        ac_rfl
      rw [hquad_dot, hrow0, hrow1, hrow2, mul_zero, mul_zero,
          OrderedField.zero_add, OrderedField.zero_add]
    rw [hq3] at h3
    have hinv := div_pos OrderedField.zero_lt_one hm2_pos
    have h4 := OrderedField.mul_pos hinv h3
    rw [← OrderedField.mul_assoc,
        OrderedField.div_eq_mul_inv 1 c22 (ne_of_gt hm2_pos), OrderedField.one_mul] at h4
    exact h4
  exact ⟨h00_pos, hm2_pos, hdet_pos⟩

/-- **Unconditional Invertibility of the `3 × 3` Damped Dual-Newton Hessian:**
    For EVERY column-stochastic `4 × 4` matrix `P` and EVERY `λ > 0`, `det(H(P) + λ I₃) > 0`. -/
theorem dampedHess3_det_pos {P : Mat K 4} (hP : ColStochastic P) {lam : K} (hlam : 0 < lam) :
    0 < sym3Det (dampedHess3 P lam) :=
  (sym3_det_pos_of_strict_pd (fun _ _ _ hne => dampedHess3_strict_pd hP hlam hne)).2.2

/-- **Unconditional Invertibility of Undamped Dual-Newton Hessian on Strictly Positive `P`:** -/
theorem dualHess3_det_pos {P : Mat K 4} (hP : ColStochastic P) (hpos : PosMat P) :
    0 < sym3Det (dualHess3 P) :=
  (sym3_det_pos_of_strict_pd (fun _ _ _ hne => dualHess3_strict_pd hP hpos hne)).2.2

/-- **Exact Closed-Form Branchless `3 × 3` Cramer Solver Soundness:**
    Whenever `sym3Det H ≠ 0`, `H * cramer3 H b = b` identically over any `OrderedField K`. -/
theorem cramer3_solves_exact {H : Sym3 K} (hd : sym3Det H ≠ 0) (b0 b1 b2 : K) :
    let v := cramer3 H b0 b1 b2
    sym3MulVec H v.1 v.2.1 v.2.2 = (b0, b1, b2) := by
  dsimp only [cramer3, sym3MulVec]
  let c00 := H.h11 * H.h22 - H.h12 * H.h12
  let c01 := H.h02 * H.h12 - H.h01 * H.h22
  let c02 := H.h01 * H.h12 - H.h02 * H.h11
  let c11 := H.h00 * H.h22 - H.h02 * H.h02
  let c12 := H.h01 * H.h02 - H.h00 * H.h12
  let c22 := H.h00 * H.h11 - H.h01 * H.h01
  let d := sym3Det H
  have hdiv_comb : ∀ (a b c x y z : K),
      a * (x / d) + b * (y / d) + c * (z / d) = (a * x + b * y + c * z) / d := by
    intro a b c x y z
    have hmul : (a * (x / d) + b * (y / d) + c * (z / d)) * d = a * x + b * y + c * z := by
      simp only [right_distrib, OrderedField.mul_assoc, OrderedField.div_eq_mul_inv _ d hd]
    have h1 := OrderedField.div_eq_mul_inv (a * x + b * y + c * z) d hd
    have heq : (a * (x / d) + b * (y / d) + c * (z / d)) * d =
        ((a * x + b * y + c * z) / d) * d := hmul.trans h1.symm
    have hsub : ((a * (x / d) + b * (y / d) + c * (z / d)) - (a * x + b * y + c * z) / d) * d = 0 := by
      rw [right_distrib_sub, heq, sub_self]
    rcases mul_eq_zero_iff.mp hsub with h0 | hd0
    · have := congrArg (· + (a * x + b * y + c * z) / d) h0
      rw [sub_add_cancel, OrderedField.zero_add] at this
      exact this
    · exact absurd hd0 hd
  -- 6 cofactor orthogonality identities + 3 diagonal determinant identities
  have r00 : H.h00 * c00 + H.h01 * c01 + H.h02 * c02 = d := rfl
  have r01 : H.h00 * c01 + H.h01 * c11 + H.h02 * c12 = 0 := by
    dsimp only [c01, c11, c12]; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have ea : H.h00 * (H.h01 * H.h22) = H.h01 * (H.h00 * H.h22) := by ac_rfl
    have eb : H.h00 * (H.h02 * H.h12) = H.h02 * (H.h00 * H.h12) := by ac_rfl
    have ec : H.h01 * (H.h02 * H.h02) = H.h02 * (H.h01 * H.h02) := by ac_rfl
    rw [ea, eb, ec]
    have hre : H.h02 * (H.h00 * H.h12) + -(H.h01 * (H.h00 * H.h22)) +
        (H.h01 * (H.h00 * H.h22) + -(H.h02 * (H.h01 * H.h02))) +
        (H.h02 * (H.h01 * H.h02) + -(H.h02 * (H.h00 * H.h12))) =
        (H.h02 * (H.h00 * H.h12) + -(H.h02 * (H.h00 * H.h12))) +
        (H.h01 * (H.h00 * H.h22) + -(H.h01 * (H.h00 * H.h22))) +
        (H.h02 * (H.h01 * H.h02) + -(H.h02 * (H.h01 * H.h02))) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
        OrderedField.add_neg_cancel, add_zero, add_zero]
  have r02 : H.h00 * c02 + H.h01 * c12 + H.h02 * c22 = 0 := by
    dsimp only [c02, c12, c22]; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have ea : H.h01 * (H.h00 * H.h12) = H.h00 * (H.h01 * H.h12) := by ac_rfl
    have eb : H.h00 * (H.h02 * H.h11) = H.h02 * (H.h00 * H.h11) := by ac_rfl
    have ec : H.h02 * (H.h01 * H.h01) = H.h01 * (H.h01 * H.h02) := by ac_rfl
    rw [ea, eb, ec]
    have hre : H.h00 * (H.h01 * H.h12) + -(H.h02 * (H.h00 * H.h11)) +
        (H.h01 * (H.h01 * H.h02) + -(H.h00 * (H.h01 * H.h12))) +
        (H.h02 * (H.h00 * H.h11) + -(H.h01 * (H.h01 * H.h02))) =
        (H.h00 * (H.h01 * H.h12) + -(H.h00 * (H.h01 * H.h12))) +
        (H.h02 * (H.h00 * H.h11) + -(H.h02 * (H.h00 * H.h11))) +
        (H.h01 * (H.h01 * H.h02) + -(H.h01 * (H.h01 * H.h02))) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
        OrderedField.add_neg_cancel, add_zero, add_zero]
  have r10 : H.h01 * c00 + H.h11 * c01 + H.h12 * c02 = 0 := by
    dsimp only [c00, c01, c02]; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have ea : H.h11 * (H.h01 * H.h22) = H.h01 * (H.h11 * H.h22) := by ac_rfl
    have eb : H.h12 * (H.h01 * H.h12) = H.h01 * (H.h12 * H.h12) := by ac_rfl
    have ec : H.h12 * (H.h02 * H.h11) = H.h11 * (H.h02 * H.h12) := by ac_rfl
    rw [ea, eb, ec]
    have hre : H.h01 * (H.h11 * H.h22) + -(H.h01 * (H.h12 * H.h12)) +
        (H.h11 * (H.h02 * H.h12) + -(H.h01 * (H.h11 * H.h22))) +
        (H.h01 * (H.h12 * H.h12) + -(H.h11 * (H.h02 * H.h12))) =
        (H.h01 * (H.h11 * H.h22) + -(H.h01 * (H.h11 * H.h22))) +
        (H.h01 * (H.h12 * H.h12) + -(H.h01 * (H.h12 * H.h12))) +
        (H.h11 * (H.h02 * H.h12) + -(H.h11 * (H.h02 * H.h12))) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
        OrderedField.add_neg_cancel, add_zero, add_zero]
  have r11 : H.h01 * c01 + H.h11 * c11 + H.h12 * c12 = d := by
    dsimp only [d, sym3Det, c00, c01, c02, c11, c12]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have ea : H.h11 * (H.h00 * H.h22) = H.h00 * (H.h11 * H.h22) := by ac_rfl
    have eb : H.h11 * (H.h02 * H.h02) = H.h02 * (H.h02 * H.h11) := by ac_rfl
    have ec : H.h12 * (H.h01 * H.h02) = H.h02 * (H.h01 * H.h12) := by ac_rfl
    have ed : H.h12 * (H.h00 * H.h12) = H.h00 * (H.h12 * H.h12) := by ac_rfl
    rw [ea, eb, ec, ed]; ac_rfl
  have r12 : H.h01 * c02 + H.h11 * c12 + H.h12 * c22 = 0 := by
    dsimp only [c02, c12, c22]; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have ea : H.h12 * (H.h01 * H.h01) = H.h01 * (H.h01 * H.h12) := by ac_rfl
    have eb : H.h01 * (H.h02 * H.h11) = H.h11 * (H.h01 * H.h02) := by ac_rfl
    have ec : H.h11 * (H.h00 * H.h12) = H.h12 * (H.h00 * H.h11) := by ac_rfl
    rw [ea, eb, ec]
    have hre : H.h01 * (H.h01 * H.h12) + -(H.h11 * (H.h01 * H.h02)) +
        (H.h11 * (H.h01 * H.h02) + -(H.h12 * (H.h00 * H.h11))) +
        (H.h12 * (H.h00 * H.h11) + -(H.h01 * (H.h01 * H.h12))) =
        (H.h01 * (H.h01 * H.h12) + -(H.h01 * (H.h01 * H.h12))) +
        (H.h11 * (H.h01 * H.h02) + -(H.h11 * (H.h01 * H.h02))) +
        (H.h12 * (H.h00 * H.h11) + -(H.h12 * (H.h00 * H.h11))) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
        OrderedField.add_neg_cancel, add_zero, add_zero]
  have r20 : H.h02 * c00 + H.h12 * c01 + H.h22 * c02 = 0 := by
    dsimp only [c00, c01, c02]; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have ea : H.h22 * (H.h02 * H.h11) = H.h02 * (H.h11 * H.h22) := by ac_rfl
    have eb : H.h12 * (H.h02 * H.h12) = H.h02 * (H.h12 * H.h12) := by ac_rfl
    have ec : H.h12 * (H.h01 * H.h22) = H.h22 * (H.h01 * H.h12) := by ac_rfl
    rw [ea, eb, ec]
    have hre : H.h02 * (H.h11 * H.h22) + -(H.h02 * (H.h12 * H.h12)) +
        (H.h02 * (H.h12 * H.h12) + -(H.h22 * (H.h01 * H.h12))) +
        (H.h22 * (H.h01 * H.h12) + -(H.h02 * (H.h11 * H.h22))) =
        (H.h02 * (H.h11 * H.h22) + -(H.h02 * (H.h11 * H.h22))) +
        (H.h02 * (H.h12 * H.h12) + -(H.h02 * (H.h12 * H.h12))) +
        (H.h22 * (H.h01 * H.h12) + -(H.h22 * (H.h01 * H.h12))) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
        OrderedField.add_neg_cancel, add_zero, add_zero]
  have r21 : H.h02 * c01 + H.h12 * c11 + H.h22 * c12 = 0 := by
    dsimp only [c01, c11, c12]; simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have ea : H.h22 * (H.h00 * H.h12) = H.h12 * (H.h00 * H.h22) := by ac_rfl
    have eb : H.h12 * (H.h02 * H.h02) = H.h02 * (H.h02 * H.h12) := by ac_rfl
    have ec : H.h02 * (H.h01 * H.h22) = H.h22 * (H.h01 * H.h02) := by ac_rfl
    rw [ea, eb, ec]
    have hre : H.h02 * (H.h02 * H.h12) + -(H.h22 * (H.h01 * H.h02)) +
        (H.h12 * (H.h00 * H.h22) + -(H.h02 * (H.h02 * H.h12))) +
        (H.h22 * (H.h01 * H.h02) + -(H.h12 * (H.h00 * H.h22))) =
        (H.h02 * (H.h02 * H.h12) + -(H.h02 * (H.h02 * H.h12))) +
        (H.h22 * (H.h01 * H.h02) + -(H.h22 * (H.h01 * H.h02))) +
        (H.h12 * (H.h00 * H.h22) + -(H.h12 * (H.h00 * H.h22))) := by ac_rfl
    rw [hre, OrderedField.add_neg_cancel, OrderedField.add_neg_cancel,
        OrderedField.add_neg_cancel, add_zero, add_zero]
  have r22 : H.h02 * c02 + H.h12 * c12 + H.h22 * c22 = d := by
    dsimp only [d, sym3Det, c00, c01, c02, c12, c22]
    simp only [OrderedField.sub_eq_add_neg, OrderedField.left_distrib, mul_neg]
    have ea : H.h02 * (H.h01 * H.h12) = H.h01 * (H.h02 * H.h12) := by ac_rfl
    have ec : H.h12 * (H.h01 * H.h02) = H.h02 * (H.h01 * H.h12) := by ac_rfl
    have ed : H.h12 * (H.h00 * H.h12) = H.h00 * (H.h12 * H.h12) := by ac_rfl
    have ee : H.h22 * (H.h00 * H.h11) = H.h00 * (H.h11 * H.h22) := by ac_rfl
    have ef : H.h22 * (H.h01 * H.h01) = H.h01 * (H.h01 * H.h22) := by ac_rfl
    rw [ec, ea, ed, ee, ef]; ac_rfl
  have hmul_div : ∀ x : K, (d * x) / d = x := by
    intro x
    have h1 : ((d * x) / d) * d = x * d := by
      rw [OrderedField.div_eq_mul_inv (d * x) d hd, OrderedField.mul_comm]
    have hsub : ((d * x) / d - x) * d = 0 := by rw [right_distrib_sub, h1, sub_self]
    rcases mul_eq_zero_iff.mp hsub with h0 | hd0
    · have := congrArg (· + x) h0; rw [sub_add_cancel, OrderedField.zero_add] at this; exact this
    · exact absurd hd0 hd
  have hcomp0 : (H.h00 * (c00 * b0 + c01 * b1 + c02 * b2) +
      H.h01 * (c01 * b0 + c11 * b1 + c12 * b2) +
      H.h02 * (c02 * b0 + c12 * b1 + c22 * b2)) / d = b0 := by
    have hre : H.h00 * (c00 * b0 + c01 * b1 + c02 * b2) +
        H.h01 * (c01 * b0 + c11 * b1 + c12 * b2) +
        H.h02 * (c02 * b0 + c12 * b1 + c22 * b2) =
        (H.h00 * c00 + H.h01 * c01 + H.h02 * c02) * b0 +
        (H.h00 * c01 + H.h01 * c11 + H.h02 * c12) * b1 +
        (H.h00 * c02 + H.h01 * c12 + H.h02 * c22) * b2 := by
      simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
    rw [hre, r00, r01, r02, zero_mul, zero_mul, add_zero, add_zero, hmul_div]
  have hcomp1 : (H.h01 * (c00 * b0 + c01 * b1 + c02 * b2) +
      H.h11 * (c01 * b0 + c11 * b1 + c12 * b2) +
      H.h12 * (c02 * b0 + c12 * b1 + c22 * b2)) / d = b1 := by
    have hre : H.h01 * (c00 * b0 + c01 * b1 + c02 * b2) +
        H.h11 * (c01 * b0 + c11 * b1 + c12 * b2) +
        H.h12 * (c02 * b0 + c12 * b1 + c22 * b2) =
        (H.h01 * c00 + H.h11 * c01 + H.h12 * c02) * b0 +
        (H.h01 * c01 + H.h11 * c11 + H.h12 * c12) * b1 +
        (H.h01 * c02 + H.h11 * c12 + H.h12 * c22) * b2 := by
      simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
    rw [hre, r10, r11, r12, zero_mul, zero_mul, OrderedField.zero_add, add_zero, hmul_div]
  have hcomp2 : (H.h02 * (c00 * b0 + c01 * b1 + c02 * b2) +
      H.h12 * (c01 * b0 + c11 * b1 + c12 * b2) +
      H.h22 * (c02 * b0 + c12 * b1 + c22 * b2)) / d = b2 := by
    have hre : H.h02 * (c00 * b0 + c01 * b1 + c02 * b2) +
        H.h12 * (c01 * b0 + c11 * b1 + c12 * b2) +
        H.h22 * (c02 * b0 + c12 * b1 + c22 * b2) =
        (H.h02 * c00 + H.h12 * c01 + H.h22 * c02) * b0 +
        (H.h02 * c01 + H.h12 * c11 + H.h22 * c12) * b1 +
        (H.h02 * c02 + H.h12 * c12 + H.h22 * c22) * b2 := by
      simp only [OrderedField.left_distrib, right_distrib]; ac_rfl
    rw [hre, r20, r21, r22, zero_mul, zero_mul, OrderedField.zero_add, OrderedField.zero_add, hmul_div]
  rw [hdiv_comb, hdiv_comb, hdiv_comb, hcomp0, hcomp1, hcomp2]

/-- **Unconditional Strict Descent of the Branchless `3 × 3` Cramer Dual-Newton Step:**
    For EVERY column-stochastic `P`, `λ > 0`, and non-stationary gradient `g = (g0, g1, g2) ≠ 0`,
    the Newton step `Δu = cramer3 (dampedHess3 P λ) (-g)` satisfies `gᵀ Δu < 0`. -/
theorem cramer3_newton_strict_descent {P : Mat K 4} (hP : ColStochastic P) {lam : K} (hlam : 0 < lam)
    {g0 g1 g2 : K} (hne : g0 ≠ 0 ∨ g1 ≠ 0 ∨ g2 ≠ 0) :
    let H := dampedHess3 P lam
    let du := cramer3 H (-g0) (-g1) (-g2)
    dot3 g0 g1 g2 du.1 du.2.1 du.2.2 < 0 := by
  dsimp only []
  let H := dampedHess3 P lam
  let du := cramer3 H (-g0) (-g1) (-g2)
  have hd : sym3Det H ≠ 0 := ne_of_gt (dampedHess3_det_pos hP hlam)
  have hsol := cramer3_solves_exact hd (-g0) (-g1) (-g2)
  dsimp only [sym3MulVec] at hsol
  have he0 : H.h00 * du.1 + H.h01 * du.2.1 + H.h02 * du.2.2 = -g0 := congrArg Prod.fst hsol
  have he1 : H.h01 * du.1 + H.h11 * du.2.1 + H.h12 * du.2.2 = -g1 :=
    congrArg (fun p => p.2.1) hsol
  have he2 : H.h02 * du.1 + H.h12 * du.2.1 + H.h22 * du.2.2 = -g2 :=
    congrArg (fun p => p.2.2) hsol
  have hdu_ne : du.1 ≠ 0 ∨ du.2.1 ≠ 0 ∨ du.2.2 ≠ 0 := by
    by_cases h0 : du.1 = 0
    · by_cases h1 : du.2.1 = 0
      · by_cases h2 : du.2.2 = 0
        · exfalso
          rw [h0, h1, h2, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at he0 he1 he2
          rcases hne with hg0 | hg1 | hg2
          · exact hg0 (by have := congrArg (-·) he0; rw [neg_zero, neg_neg] at this; exact this.symm)
          · exact hg1 (by have := congrArg (-·) he1; rw [neg_zero, neg_neg] at this; exact this.symm)
          · exact hg2 (by have := congrArg (-·) he2; rw [neg_zero, neg_neg] at this; exact this.symm)
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h1)
    · exact Or.inl h0
  have hq_pos : 0 < quadForm3 H du.1 du.2.1 du.2.2 := dampedHess3_strict_pd hP hlam hdu_ne
  have hq_eq : quadForm3 H du.1 du.2.1 du.2.2 = -dot3 g0 g1 g2 du.1 du.2.1 du.2.2 := by
    have hdot : quadForm3 H du.1 du.2.1 du.2.2 =
        du.1 * (H.h00 * du.1 + H.h01 * du.2.1 + H.h02 * du.2.2) +
        du.2.1 * (H.h01 * du.1 + H.h11 * du.2.1 + H.h12 * du.2.2) +
        du.2.2 * (H.h02 * du.1 + H.h12 * du.2.1 + H.h22 * du.2.2) := by
      unfold quadForm3
      simp only [OrderedField.left_distrib, right_distrib, OrderedField.one_mul]; ac_rfl
    rw [hdot, he0, he1, he2]
    unfold dot3
    simp only [mul_neg, neg_add]
    have c0 : g0 * du.1 = du.1 * g0 := OrderedField.mul_comm g0 du.1
    have c1 : g1 * du.2.1 = du.2.1 * g1 := OrderedField.mul_comm g1 du.2.1
    have c2 : g2 * du.2.2 = du.2.2 * g2 := OrderedField.mul_comm g2 du.2.2
    rw [c0, c1, c2]
  rw [hq_eq] at hq_pos
  have hneg := add_lt_add_right hq_pos (dot3 g0 g1 g2 du.1 du.2.1 du.2.2)
  rw [OrderedField.zero_add, neg_add_cancel] at hneg
  exact hneg

end DualNewton3

end MHCCert
