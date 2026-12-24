import MHCCert.OrderedField

/-!
# Pure-Kernel Algebraic Birkhoff Polytope, Composite Amax Gain, Schur's Test, and `BvN-24`

100% pure-kernel Lean 4.37.0 (zero Mathlib, zero `sorry`, zero `native_decide`).
Proves unconditionally over ANY `OrderedField K`:
1. Compositional closure of row-stochastic, column-stochastic, and doubly-stochastic
   (Birkhoff polytope) `n × n` matrices under arbitrary-depth matrix products.
2. Exact universal `n`-ceiling theorem: any finite product of row-stochastic `n × n`
   matrices has exact forward Amax gain `1` and backward column-sum gain `≤ n`.
3. Pure-algebraic weighted Cauchy–Schwarz and Schur's test (`‖M x‖₂² ≤ R · C · ‖x‖₂²`),
   yielding exact spectral non-expansiveness (`‖M x‖₂² ≤ ‖x‖₂²`) for Birkhoff matrices
   and exact `(1 + δ)` spectral bounds for finite-iteration Sinkhorn matrices.
4. Exact zero-iteration `BvN-24` Birkhoff–von Neumann parameterization over all `4! = 24`
   permutations of `S₄`: exact double stochasticity, exact `ℓ₂` non-expansiveness, and
   exact unit composite gain across arbitrary network depth `L`.
-/

namespace MHCCert

section FinSum

variable {K : Type u} [OrderedField K]

/-- Finite sum `∑_{i : Fin n} f i` defined by recursion on `n`. -/
def sumN : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | m + 1, f => sumN m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨m, Nat.lt_succ_self m⟩

theorem sumN_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumN]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem sumN_zero (n : Nat) : sumN n (fun _ => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumN, ih, add_zero]

theorem sumN_add {n : Nat} (f g : Fin n → K) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp only [sumN, OrderedField.zero_add]
  | succ m ih =>
    simp only [sumN]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    ac_rfl

theorem sumN_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp only [sumN, mul_zero]
  | succ m ih =>
    simp only [sumN]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), OrderedField.left_distrib]

theorem sumN_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => simp only [sumN, zero_mul]
  | succ m ih =>
    simp only [sumN]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), right_distrib]

theorem sumN_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumN n f := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ m ih =>
    simp only [sumN]
    exact add_nonneg (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (h ⟨m, Nat.lt_succ_self m⟩)

theorem sumN_le_sumN {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    sumN n f ≤ sumN n g := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ m ih =>
    simp only [sumN]
    exact add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (h ⟨m, Nat.lt_succ_self m⟩)

theorem sumN_swap {m n : Nat} (f : Fin m → Fin n → K) :
    sumN m (fun i => sumN n (fun j => f i j)) = sumN n (fun j => sumN m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumN]
    rw [sumN_zero]
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j), ← sumN_add]

theorem sumN_const (n : Nat) (c : K) :
    sumN n (fun _ => c) = ofNat K n * c := by
  induction n with
  | zero => simp only [sumN, ofNat, zero_mul]
  | succ m ih =>
    simp only [sumN, ih, ofNat, right_distrib, OrderedField.one_mul]

theorem sumN_elem_le_of_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) (k : Fin n) :
    f k ≤ sumN n f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumN]
    by_cases hk : k.val < m
    · have h1 := ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ⟨k.val, hk⟩
      have h2 := add_le_add h1 (h ⟨m, Nat.lt_succ_self m⟩)
      rw [add_zero] at h2
      exact h2
    · have hkm : k = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; dsimp only []; have := k.isLt; omega
      subst hkm
      have h1 := sumN_nonneg (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      have h2 := add_le_add h1 (OrderedField.le_refl (f ⟨m, Nat.lt_succ_self m⟩))
      rw [OrderedField.zero_add] at h2
      exact h2

theorem sumN_single {n : Nat} (k : Fin n) (c : K) :
    sumN n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumN]
    by_cases hk : k.val < m
    · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
        intro heq; have hval : m = k.val := congrArg Fin.val heq; omega
      simp only [hne, ↓reduceIte, add_zero]
      have hcongr : sumN m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k then c else 0) =
          sumN m (fun i => if i = ⟨k.val, hk⟩ then c else 0) := by
        apply sumN_congr; intro i
        by_cases hi : i.val = k.val
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = k := Fin.ext hi
          have h2 : i = ⟨k.val, hk⟩ := Fin.ext hi
          rw [h1, h2]; simp only [↓reduceIte]
        · have h1 : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ k := fun h => hi (congrArg Fin.val h)
          have h2 : i ≠ ⟨k.val, hk⟩ := fun h => hi (congrArg Fin.val h)
          simp [h1, h2]
      rw [hcongr, ih ⟨k.val, hk⟩]
    · have hkm : k = ⟨m, Nat.lt_succ_self m⟩ := by
        apply Fin.ext; dsimp only []; have := k.isLt; omega
      subst hkm
      simp only [↓reduceIte]
      have hz : sumN m (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ then c else 0) =
          sumN m (fun _ => (0 : K)) := by
        apply sumN_congr; intro i
        have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)) ≠ ⟨m, Nat.lt_succ_self m⟩ := by
          intro h; have hval : i.val = m := congrArg Fin.val h; have := i.isLt; omega
        simp [hne]
      rw [hz, sumN_zero, OrderedField.zero_add]

theorem sumN_pos_of_nonneg_of_pos {n : Nat} {f : Fin n → K}
    (h : ∀ i, 0 ≤ f i) (k : Fin n) (hk : 0 < f k) : 0 < sumN n f :=
  lt_of_lt_of_le hk (sumN_elem_le_of_nonneg h k)

theorem sumN_eq_sum4 (f : Fin 4 → K) :
    sumN 4 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  simp only [sumN, OrderedField.zero_add]

end FinSum

/-! ## Section 2: Matrices, Stochasticity, Birkhoff Polytope & Composite Ceilings -/

section Matrices

variable {K : Type u} [OrderedField K]

/-- Square `n × n` matrix over `K`. -/
abbrev Mat (K : Type u) (n : Nat) := Fin n → Fin n → K

/-- Identity matrix `I_n`. -/
def matId (n : Nat) : Mat K n := fun i j => if i = j then 1 else 0

/-- Matrix multiplication `(A * B)_{ij} = ∑_k A_{ik} B_{kj}`. -/
def matMul {n : Nat} (A B : Mat K n) : Mat K n :=
  fun i j => sumN n (fun k => A i k * B k j)

/-- `L`-fold matrix power `M^L`. -/
def matPow {n : Nat} (M : Mat K n) : Nat → Mat K n
  | 0 => matId n
  | L + 1 => matMul (matPow M L) M

/-- Matrix-vector product `(M x)_i = ∑_j M_{ij} x_j`. -/
def matVec {n : Nat} (M : Mat K n) (x : Fin n → K) : Fin n → K :=
  fun i => sumN n (fun j => M i j * x j)

/-- Row sum `∑_j M_{ij}`. -/
def rowSum {n : Nat} (M : Mat K n) (i : Fin n) : K :=
  sumN n (fun j => M i j)

/-- Column sum `∑_i M_{ij}`. -/
def colSum {n : Nat} (M : Mat K n) (j : Fin n) : K :=
  sumN n (fun i => M i j)

/-- Squared Euclidean norm `‖x‖₂² = ∑_i x_i²`. -/
def l2Sq {n : Nat} (x : Fin n → K) : K :=
  sumN n (fun i => x i * x i)

def NonnegMat {n : Nat} (M : Mat K n) : Prop :=
  ∀ i j, 0 ≤ M i j

def PosMat {n : Nat} (M : Mat K n) : Prop :=
  ∀ i j, 0 < M i j

def RowStochastic {n : Nat} (M : Mat K n) : Prop :=
  NonnegMat M ∧ ∀ i, rowSum M i = 1

def ColStochastic {n : Nat} (M : Mat K n) : Prop :=
  NonnegMat M ∧ ∀ j, colSum M j = 1

def DoublyStochastic {n : Nat} (M : Mat K n) : Prop :=
  RowStochastic M ∧ ColStochastic M

theorem matId_nonneg (n : Nat) : NonnegMat (matId (K := K) n) := by
  intro i j; unfold matId
  by_cases h : i = j
  · simp [h, le_of_lt OrderedField.zero_lt_one]
  · simp [h, OrderedField.le_refl]

theorem matId_doubly_stochastic (n : Nat) : DoublyStochastic (matId (K := K) n) := by
  refine ⟨⟨matId_nonneg n, fun i => ?_⟩, ⟨matId_nonneg n, fun j => ?_⟩⟩
  · unfold rowSum matId
    have hcongr : sumN n (fun j => if i = j then (1 : K) else 0) =
        sumN n (fun j => if j = i then (1 : K) else 0) := by
      apply sumN_congr; intro j; by_cases h : i = j <;> simp [h, eq_comm]
    rw [hcongr, sumN_single]
  · unfold colSum matId
    exact sumN_single j 1

theorem nonnegMat_mul {n : Nat} {A B : Mat K n}
    (hA : NonnegMat A) (hB : NonnegMat B) : NonnegMat (matMul A B) := by
  intro i j
  exact sumN_nonneg (fun k => OrderedField.mul_nonneg (hA i k) (hB k j))

theorem rowSum_matMul {n : Nat} (A B : Mat K n) (i : Fin n) :
    rowSum (matMul A B) i = sumN n (fun k => A i k * rowSum B k) := by
  unfold rowSum matMul
  rw [sumN_swap]
  apply sumN_congr; intro k
  rw [sumN_mul_left]

theorem colSum_matMul {n : Nat} (A B : Mat K n) (j : Fin n) :
    colSum (matMul A B) j = sumN n (fun k => colSum A k * B k j) := by
  unfold colSum matMul
  rw [sumN_swap]
  apply sumN_congr; intro k
  rw [sumN_mul_right]

/-- **Compositional Closure of Row-Stochastic Matrices** (arbitrary `n`). -/
theorem rowStochastic_mul_closed {n : Nat} {A B : Mat K n}
    (hA : RowStochastic A) (hB : RowStochastic B) : RowStochastic (matMul A B) := by
  refine ⟨nonnegMat_mul hA.1 hB.1, fun i => ?_⟩
  rw [rowSum_matMul]
  have h1 : sumN n (fun k => A i k * rowSum B k) = sumN n (fun k => A i k) := by
    apply sumN_congr; intro k; rw [hB.2 k, mul_one]
  rw [h1]
  exact hA.2 i

/-- **Compositional Closure of Column-Stochastic Matrices** (arbitrary `n`). -/
theorem colStochastic_mul_closed {n : Nat} {A B : Mat K n}
    (hA : ColStochastic A) (hB : ColStochastic B) : ColStochastic (matMul A B) := by
  refine ⟨nonnegMat_mul hA.1 hB.1, fun j => ?_⟩
  rw [colSum_matMul]
  have h1 : sumN n (fun k => colSum A k * B k j) = sumN n (fun k => B k j) := by
    apply sumN_congr; intro k; rw [hA.2 k, OrderedField.one_mul]
  rw [h1]
  exact hB.2 j

/-- **Compositional Closure of the Birkhoff Polytope** (arbitrary `n`). -/
theorem birkhoff_mul_closed {n : Nat} {A B : Mat K n}
    (hA : DoublyStochastic A) (hB : DoublyStochastic B) : DoublyStochastic (matMul A B) :=
  ⟨rowStochastic_mul_closed hA.1 hB.1, colStochastic_mul_closed hA.2 hB.2⟩

theorem rowStochastic_pow_closed {n : Nat} {M : Mat K n}
    (hM : RowStochastic M) (L : Nat) : RowStochastic (matPow M L) := by
  induction L with
  | zero => exact (matId_doubly_stochastic n).1
  | succ k ih => exact rowStochastic_mul_closed ih hM

theorem birkhoff_pow_closed {n : Nat} {M : Mat K n}
    (hM : DoublyStochastic M) (L : Nat) : DoublyStochastic (matPow M L) := by
  induction L with
  | zero => exact matId_doubly_stochastic n
  | succ k ih => exact birkhoff_mul_closed ih hM

/-- Ordered product `M₁ M₂ ⋯ M_L` of an arbitrary heterogeneous list of `n × n` matrices. -/
def matProd {n : Nat} : List (Mat K n) → Mat K n
  | [] => matId n
  | M :: Ms => matMul M (matProd Ms)

/-- **Heterogeneous Closure of Row-Stochastic Layer Products** (arbitrary distinct layers). -/
theorem rowStochastic_prod_closed {n : Nat} {Ms : List (Mat K n)}
    (hMs : ∀ M ∈ Ms, RowStochastic M) : RowStochastic (matProd Ms) := by
  induction Ms with
  | nil => exact (matId_doubly_stochastic n).1
  | cons M rest ih =>
    exact rowStochastic_mul_closed
      (hMs M (List.Mem.head rest))
      (ih (fun N hN => hMs N (List.Mem.tail M hN)))

/-- **Heterogeneous Closure of Birkhoff Polytope Layer Products** (arbitrary distinct layers). -/
theorem birkhoff_prod_closed {n : Nat} {Ms : List (Mat K n)}
    (hMs : ∀ M ∈ Ms, DoublyStochastic M) : DoublyStochastic (matProd Ms) := by
  induction Ms with
  | nil => exact matId_doubly_stochastic n
  | cons M rest ih =>
    exact birkhoff_mul_closed
      (hMs M (List.Mem.head rest))
      (ih (fun N hN => hMs N (List.Mem.tail M hN)))

theorem rowStochastic_entry_le_one {n : Nat} {M : Mat K n}
    (hM : RowStochastic M) (i j : Fin n) : M i j ≤ 1 := by
  have h1 := sumN_elem_le_of_nonneg (fun k => hM.1 i k) j
  have h2 : sumN n (fun k => M i k) = 1 := hM.2 i
  rw [h2] at h1
  exact h1

/-- **Exact Universal `n`-Ceiling Theorem for Row-Stochastic Matrices:**
    Every column sum of ANY row-stochastic `n × n` matrix is bounded above by `n`. -/
theorem rowStochastic_colSum_le_n {n : Nat} {M : Mat K n}
    (hM : RowStochastic M) (j : Fin n) : colSum M j ≤ ofNat K n := by
  unfold colSum
  have h1 := sumN_le_sumN (fun i => rowStochastic_entry_le_one hM i j)
  rw [sumN_const, mul_one] at h1
  exact h1

/-- **Universal `n`-Ceiling Across Arbitrary Depth `L` (Identical Layers):**
    Any `L`-layer power of a row-stochastic matrix has backward Amax gain `≤ n`. -/
theorem rowStochastic_pow_n_ceiling {n : Nat} {M : Mat K n}
    (hM : RowStochastic M) (L : Nat) (j : Fin n) : colSum (matPow M L) j ≤ ofNat K n :=
  rowStochastic_colSum_le_n (rowStochastic_pow_closed hM L) j

/-- **Universal `n`-Ceiling Across Arbitrary Heterogeneous Layers `M₁ ⋯ M_L`:**
    Any composite of distinct row-stochastic layer matrices (the actual mHC setting)
    has forward Amax gain `= 1` and backward Amax gain `≤ n`. -/
theorem rowStochastic_prod_n_ceiling {n : Nat} {Ms : List (Mat K n)}
    (hMs : ∀ M ∈ Ms, RowStochastic M) (j : Fin n) : colSum (matProd Ms) j ≤ ofNat K n :=
  rowStochastic_colSum_le_n (rowStochastic_prod_closed hMs) j

/-- Sum of all column sums equals `n` for any row-stochastic matrix. -/
theorem rowStochastic_sum_colSums {n : Nat} {M : Mat K n}
    (hM : RowStochastic M) : sumN n (fun j => colSum M j) = ofNat K n := by
  unfold colSum
  rw [sumN_swap]
  have h1 : sumN n (fun i => sumN n (fun j => M i j)) = sumN n (fun _ => (1 : K)) := by
    apply sumN_congr; intro i; exact hM.2 i
  rw [h1, sumN_const, mul_one]

/-- If every column-sum pair satisfies `colSum M j ≤ R * colSum M k` on a row-stochastic
    matrix (`n > 0`), then every column sum is bounded by `R`. -/
theorem rowStochastic_colSum_le_of_ratio {n : Nat} (hn : 0 < n) {M : Mat K n} {R : K}
    (hM : RowStochastic M) (hrat : ∀ j k, colSum M j ≤ R * colSum M k) (j : Fin n) :
    colSum M j ≤ R := by
  have hsum := sumN_le_sumN (fun k => hrat j k)
  rw [sumN_const, sumN_mul_left, rowStochastic_sum_colSums hM] at hsum
  have hnpos : (0 : K) < ofNat K n := ofNat_lt_of_lt hn
  have hmul : ofNat K n * colSum M j ≤ ofNat K n * R := by
    rw [OrderedField.mul_comm (ofNat K n) R]
    exact hsum
  have hdiv := mul_le_mul_of_nonneg_left hmul (le_of_lt (div_pos OrderedField.zero_lt_one hnpos))
  have hcancel : ∀ z : K, (1 / ofNat K n) * (ofNat K n * z) = z := by
    intro z
    rw [← OrderedField.mul_assoc, OrderedField.div_eq_mul_inv 1 (ofNat K n) (ne_of_gt hnpos),
        OrderedField.one_mul]
  rw [hcancel, hcancel] at hdiv
  exact hdiv

/-! ## Section 3: Pure-Algebraic Weighted Cauchy–Schwarz & Schur's Test -/

theorem two_mul_le_sq_add_sq (a b : K) : a * b + a * b ≤ a * a + b * b := by
  have h := sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = (a * a + b * b) - (a * b + a * b) := by
    rw [left_distrib_sub, right_distrib_sub, right_distrib_sub,
        OrderedField.mul_comm b a]
    simp only [OrderedField.sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  rw [hexp] at h
  exact sub_nonneg.mp h

/-- Pure-algebraic weighted Cauchy–Schwarz over any `OrderedField K`:
    `(∑ w_j x_j)² ≤ (∑ w_j) · (∑ w_j x_j²)`. -/
theorem weighted_cauchy_schwarz {n : Nat} {w : Fin n → K} (hw : ∀ j, 0 ≤ w j) (x : Fin n → K) :
    sumN n (fun j => w j * x j) * sumN n (fun j => w j * x j) ≤
      sumN n w * sumN n (fun j => w j * (x j * x j)) := by
  have h2 : (1 + 1 : K) * (sumN n (fun j => w j * x j) * sumN n (fun j => w j * x j)) ≤
      (1 + 1 : K) * (sumN n w * sumN n (fun j => w j * (x j * x j))) := by
    have hL : (1 + 1 : K) * (sumN n (fun j => w j * x j) * sumN n (fun j => w j * x j)) =
        sumN n (fun a => sumN n (fun b => w a * w b * (x a * x b + x a * x b))) := by
      rw [right_distrib, OrderedField.one_mul]
      have hprod : sumN n (fun j => w j * x j) * sumN n (fun j => w j * x j) =
          sumN n (fun a => sumN n (fun b => w a * w b * (x a * x b))) := by
        rw [← sumN_mul_right]
        apply sumN_congr; intro a
        rw [← sumN_mul_left]
        apply sumN_congr; intro b; ac_rfl
      rw [hprod, ← sumN_add]
      apply sumN_congr; intro a
      rw [← sumN_add]
      apply sumN_congr; intro b
      rw [OrderedField.left_distrib]
    have hR : (1 + 1 : K) * (sumN n w * sumN n (fun j => w j * (x j * x j))) =
        sumN n (fun a => sumN n (fun b => w a * w b * (x a * x a + x b * x b))) := by
      rw [right_distrib, OrderedField.one_mul]
      have h1 : sumN n w * sumN n (fun j => w j * (x j * x j)) =
          sumN n (fun a => sumN n (fun b => w a * w b * (x b * x b))) := by
        rw [← sumN_mul_right]
        apply sumN_congr; intro a
        rw [← sumN_mul_left]
        apply sumN_congr; intro b; ac_rfl
      have h2' : sumN n w * sumN n (fun j => w j * (x j * x j)) =
          sumN n (fun a => sumN n (fun b => w a * w b * (x a * x a))) := by
        rw [h1, sumN_swap]
        apply sumN_congr; intro a
        apply sumN_congr; intro b; ac_rfl
      have hsum_eq : sumN n w * sumN n (fun j => w j * (x j * x j)) +
          sumN n w * sumN n (fun j => w j * (x j * x j)) =
          sumN n (fun a => sumN n (fun b => w a * w b * (x a * x a))) +
          sumN n (fun a => sumN n (fun b => w a * w b * (x b * x b))) := by
        have hstep := congrArg (· + sumN n w * sumN n (fun j => w j * (x j * x j))) h2'
        exact hstep.trans (congrArg (sumN n (fun a => sumN n (fun b => w a * w b * (x a * x a))) + ·) h1)
      rw [hsum_eq, ← sumN_add]
      apply sumN_congr; intro a
      rw [← sumN_add]
      apply sumN_congr; intro b
      rw [OrderedField.left_distrib]
    rw [hL, hR]
    apply sumN_le_sumN; intro a
    apply sumN_le_sumN; intro b
    exact mul_le_mul_of_nonneg_left (two_mul_le_sq_add_sq (x a) (x b))
      (OrderedField.mul_nonneg (hw a) (hw b))
  have htwo_pos : (0 : K) < 1 + 1 := add_pos OrderedField.zero_lt_one OrderedField.zero_lt_one
  have hdiv := mul_le_mul_of_nonneg_left h2 (le_of_lt (div_pos OrderedField.zero_lt_one htwo_pos))
  have hcancel : ∀ z : K, (1 / (1 + 1 : K)) * ((1 + 1 : K) * z) = z := by
    intro z
    rw [← OrderedField.mul_assoc,
        OrderedField.div_eq_mul_inv 1 (1 + 1) (ne_of_gt htwo_pos), OrderedField.one_mul]
  rw [hcancel, hcancel] at hdiv
  exact hdiv

/-- **Pure-Algebraic Schur's Test (Spectral Operator Norm Bound):**
    For ANY nonnegative `n × n` matrix `M` with row sums `≤ R` (`0 ≤ R`) and column sums `≤ C`,
    for EVERY vector `x : Fin n → K`, `‖M x‖₂² ≤ R · C · ‖x‖₂²`. -/
theorem schur_test_l2_bound {n : Nat} {M : Mat K n} {R C : K}
    (hM : NonnegMat M) (hR0 : 0 ≤ R)
    (hR : ∀ i, rowSum M i ≤ R) (hC : ∀ j, colSum M j ≤ C) (x : Fin n → K) :
    l2Sq (matVec M x) ≤ R * C * l2Sq x := by
  unfold l2Sq matVec
  have hstep1 : sumN n (fun i => sumN n (fun j => M i j * x j) * sumN n (fun j => M i j * x j)) ≤
      sumN n (fun i => R * sumN n (fun j => M i j * (x j * x j))) := by
    apply sumN_le_sumN; intro i
    have hcs := weighted_cauchy_schwarz (fun j => hM i j) x
    have hsum_nonneg : 0 ≤ sumN n (fun j => M i j * (x j * x j)) :=
      sumN_nonneg (fun j => OrderedField.mul_nonneg (hM i j) (sq_nonneg (x j)))
    exact OrderedField.le_trans hcs (mul_le_mul_of_nonneg_right (hR i) hsum_nonneg)
  have hstep2 : sumN n (fun i => R * sumN n (fun j => M i j * (x j * x j))) =
      R * sumN n (fun j => colSum M j * (x j * x j)) := by
    rw [sumN_mul_left, sumN_swap]
    congr 1
    apply sumN_congr; intro j
    rw [sumN_mul_right]; rfl
  have hstep3 : R * sumN n (fun j => colSum M j * (x j * x j)) ≤
      R * C * sumN n (fun j => x j * x j) := by
    rw [OrderedField.mul_assoc, ← sumN_mul_left C]
    exact mul_le_mul_of_nonneg_left
      (sumN_le_sumN (fun j => mul_le_mul_of_nonneg_right (hC j) (sq_nonneg (x j)))) hR0
  exact OrderedField.le_trans hstep1 (hstep2 ▸ hstep3)

/-- **Birkhoff Polytope Spectral Non-Expansiveness:**
    Every doubly stochastic matrix satisfies `‖M x‖₂² ≤ ‖x‖₂²` unconditionally. -/
theorem birkhoff_l2_nonexpansive {n : Nat} {M : Mat K n}
    (hM : DoublyStochastic M) (x : Fin n → K) :
    l2Sq (matVec M x) ≤ l2Sq x := by
  have h := schur_test_l2_bound (R := (1 : K)) (C := (1 : K)) hM.1.1
    (le_of_lt OrderedField.zero_lt_one)
    (fun i => by rw [hM.1.2 i]; exact OrderedField.le_refl (1 : K))
    (fun j => by rw [hM.2.2 j]; exact OrderedField.le_refl (1 : K)) x
  rw [mul_one, OrderedField.one_mul] at h
  exact h

/-- **Finite-Iteration Sinkhorn `ℓ₂` Spectral Gain Bound:**
    If `M` is row-stochastic with column-sum excess `≤ δ`, then `‖M x‖₂² ≤ (1 + δ) ‖x‖₂²`. -/
theorem finite_sinkhorn_l2_bound {n : Nat} {M : Mat K n} {δ : K}
    (hM : RowStochastic M) (hC : ∀ j, colSum M j ≤ 1 + δ) (x : Fin n → K) :
    l2Sq (matVec M x) ≤ (1 + δ) * l2Sq x := by
  have h := schur_test_l2_bound (R := (1 : K)) (C := 1 + δ) hM.1
    (le_of_lt OrderedField.zero_lt_one)
    (fun i => by rw [hM.2 i]; exact OrderedField.le_refl (1 : K)) hC x
  rw [OrderedField.one_mul] at h
  exact h

/-- **Universal Depth-`L` Spectral Ceiling for Finite-Iteration Row-Stochastic `mHC`:**
    `‖M^L x‖₂² ≤ n · ‖x‖₂²` for ALL depths `L ≥ 0`. -/
theorem rowStochastic_pow_l2_n_ceiling {n : Nat} {M : Mat K n}
    (hM : RowStochastic M) (L : Nat) (x : Fin n → K) :
    l2Sq (matVec (matPow M L) x) ≤ ofNat K n * l2Sq x := by
  have hp := rowStochastic_pow_closed hM L
  have h := schur_test_l2_bound (R := (1 : K)) (C := ofNat K n) hp.1
    (le_of_lt OrderedField.zero_lt_one)
    (fun i => by rw [hp.2 i]; exact OrderedField.le_refl (1 : K))
    (fun j => rowStochastic_colSum_le_n hp j) x
  rw [OrderedField.one_mul] at h
  exact h

/-! ## Section 4: Exact Zero-Iteration `BvN-24` Birkhoff–von Neumann Parameterization (`n = 4`) -/

/-- Helper constructing `Fin 4 → Fin 4` without external dependencies. -/
def mk4 (a b c d : Fin 4) : Fin 4 → Fin 4 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- Explicit enumeration of all `4! = 24` permutations of `Fin 4` (`S₄`). -/
def s4Perm (k : Fin 24) : Fin 4 → Fin 4 :=
  match k.val with
  | 0  => mk4 0 1 2 3 | 1  => mk4 0 1 3 2 | 2  => mk4 0 2 1 3 | 3  => mk4 0 2 3 1
  | 4  => mk4 0 3 1 2 | 5  => mk4 0 3 2 1 | 6  => mk4 1 0 2 3 | 7  => mk4 1 0 3 2
  | 8  => mk4 1 2 0 3 | 9  => mk4 1 2 3 0 | 10 => mk4 1 3 0 2 | 11 => mk4 1 3 2 0
  | 12 => mk4 2 0 1 3 | 13 => mk4 2 0 3 1 | 14 => mk4 2 1 0 3 | 15 => mk4 2 1 3 0
  | 16 => mk4 2 3 0 1 | 17 => mk4 2 3 1 0 | 18 => mk4 3 0 1 2 | 19 => mk4 3 0 2 1
  | 20 => mk4 3 1 0 2 | 21 => mk4 3 1 2 0 | 22 => mk4 3 2 0 1 | _  => mk4 3 2 1 0

/-- Explicit inverse permutation `π⁻¹` for each `π ∈ S₄`. -/
def s4Inv (k : Fin 24) (j : Fin 4) : Fin 4 :=
  if s4Perm k 0 == j then 0
  else if s4Perm k 1 == j then 1
  else if s4Perm k 2 == j then 2
  else 3

/-- Boolean check that every `s4Perm k` is bijective with inverse `s4Inv k`. -/
def checkS4Bijective : Bool :=
  (List.range 24).all fun k =>
    if hk : k < 24 then
      (List.range 4).all fun i =>
        if hi : i < 4 then
          s4Perm ⟨k, hk⟩ (s4Inv ⟨k, hk⟩ ⟨i, hi⟩) == ⟨i, hi⟩ &&
          s4Inv ⟨k, hk⟩ (s4Perm ⟨k, hk⟩ ⟨i, hi⟩) == ⟨i, hi⟩
        else false
    else false

theorem checkS4Bijective_true : checkS4Bijective = true := by decide

theorem checkS4Bijective_sound (h : checkS4Bijective = true) (k : Fin 24) (i : Fin 4) :
    s4Perm k (s4Inv k i) = i ∧ s4Inv k (s4Perm k i) = i := by
  unfold checkS4Bijective at h
  rw [List.all_eq_true] at h
  have hk := h k.val (List.mem_range.mpr k.isLt)
  simp only [k.isLt, ↓reduceDIte, List.all_eq_true] at hk
  have hi := hk i.val (List.mem_range.mpr i.isLt)
  simp only [i.isLt, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hi
  exact hi

/-- Exact permutation matrix `P_π` for `π : Fin 4 → Fin 4`. -/
def permMat4 (π : Fin 4 → Fin 4) : Mat K 4 :=
  fun i j => if π i = j then 1 else 0

theorem permMat4_rowSum (π : Fin 4 → Fin 4) (i : Fin 4) :
    rowSum (permMat4 (K := K) π) i = 1 := by
  unfold rowSum permMat4
  have hcongr : sumN 4 (fun j => if π i = j then (1 : K) else 0) =
      sumN 4 (fun j => if j = π i then (1 : K) else 0) := by
    apply sumN_congr; intro j
    by_cases h : π i = j
    · subst h; simp
    · have h' : j ≠ π i := fun heq => h heq.symm
      simp [h, h']
  rw [hcongr, sumN_single]

theorem permMat4_s4_colSum (k : Fin 24) (j : Fin 4) :
    colSum (permMat4 (K := K) (s4Perm k)) j = 1 := by
  have hbij := checkS4Bijective_sound checkS4Bijective_true k
  unfold colSum permMat4
  have hcongr : sumN 4 (fun i => if s4Perm k i = j then (1 : K) else 0) =
      sumN 4 (fun i => if i = s4Inv k j then (1 : K) else 0) := by
    apply sumN_congr; intro i
    by_cases h : i = s4Inv k j
    · subst h
      have hp : s4Perm k (s4Inv k j) = j := (hbij j).1
      simp [hp]
    · have hp : s4Perm k i ≠ j := fun heq => h (by rw [← (hbij i).2, heq])
      simp [h, hp]
  rw [hcongr, sumN_single]

/-- Zero-iteration `BvN-24` Birkhoff–von Neumann matrix `H(w) = ∑_{k=0}^{23} w_k P_{π_k}`. -/
def bvn24Mat (w : Fin 24 → K) : Mat K 4 :=
  fun i j => sumN 24 (fun k => w k * permMat4 (s4Perm k) i j)

theorem bvn24_nonneg {w : Fin 24 → K} (hw : ∀ k, 0 ≤ w k) :
    NonnegMat (bvn24Mat w) := by
  intro i j
  apply sumN_nonneg; intro k
  unfold permMat4
  by_cases h : s4Perm k i = j
  · simp [h, mul_one, hw k]
  · simp [h, mul_zero, OrderedField.le_refl]

theorem bvn24_rowSum_eq_sum (w : Fin 24 → K) (i : Fin 4) :
    rowSum (bvn24Mat w) i = sumN 24 w := by
  unfold rowSum bvn24Mat
  rw [sumN_swap]
  apply sumN_congr; intro k
  rw [sumN_mul_left]
  change w k * rowSum (permMat4 (K := K) (s4Perm k)) i = w k
  rw [permMat4_rowSum, mul_one]

theorem bvn24_colSum_eq_sum (w : Fin 24 → K) (j : Fin 4) :
    colSum (bvn24Mat w) j = sumN 24 w := by
  unfold colSum bvn24Mat
  rw [sumN_swap]
  apply sumN_congr; intro k
  rw [sumN_mul_left]
  change w k * colSum (permMat4 (K := K) (s4Perm k)) j = w k
  rw [permMat4_s4_colSum, mul_one]

/-- **Exact Zero-Iteration `BvN-24` Birkhoff Polytope Theorem:**
    For EVERY simplex vector `w ∈ Δ₂₃` (`w_k ≥ 0`, `∑ w_k = 1`) over ANY `OrderedField K`,
    `bvn24Mat w` is EXACTLY doubly stochastic (`rowSum = 1`, `colSum = 1`). -/
theorem bvn24_doubly_stochastic {w : Fin 24 → K}
    (hw : ∀ k, 0 ≤ w k) (hsum : sumN 24 w = 1) :
    DoublyStochastic (bvn24Mat w) := by
  refine ⟨⟨bvn24_nonneg hw, fun i => ?_⟩, ⟨bvn24_nonneg hw, fun j => ?_⟩⟩
  · rw [bvn24_rowSum_eq_sum, hsum]
  · rw [bvn24_colSum_eq_sum, hsum]

/-- **Exact `BvN-24` Spectral Non-Expansiveness (`‖H(w) x‖₂² ≤ ‖x‖₂²`).** -/
theorem bvn24_l2_nonexpansive {w : Fin 24 → K}
    (hw : ∀ k, 0 ≤ w k) (hsum : sumN 24 w = 1) (x : Fin 4 → K) :
    l2Sq (matVec (bvn24Mat w) x) ≤ l2Sq x :=
  birkhoff_l2_nonexpansive (bvn24_doubly_stochastic hw hsum) x

/-- **Exact Arbitrary-Depth Composite Unit Gain for `BvN-24` (`L` identical layers).** -/
theorem bvn24_pow_doubly_stochastic {w : Fin 24 → K}
    (hw : ∀ k, 0 ≤ w k) (hsum : sumN 24 w = 1) (L : Nat) :
    DoublyStochastic (matPow (bvn24Mat w) L) :=
  birkhoff_pow_closed (bvn24_doubly_stochastic hw hsum) L

/-- **Heterogeneous `ℓ₂` Ceiling for Arbitrary Distinct Row-Stochastic Layers:**
    `‖(M₁ ⋯ M_L) x‖₂² ≤ n · ‖x‖₂²`. -/
theorem rowStochastic_prod_l2_n_ceiling {n : Nat} {Ms : List (Mat K n)}
    (hMs : ∀ M ∈ Ms, RowStochastic M) (x : Fin n → K) :
    l2Sq (matVec (matProd Ms) x) ≤ ofNat K n * l2Sq x := by
  have hP := rowStochastic_prod_closed hMs
  have h1 := schur_test_l2_bound hP.1 (le_of_lt OrderedField.zero_lt_one)
    (fun i => by rw [hP.2 i]; exact OrderedField.le_refl 1)
    (fun j => rowStochastic_colSum_le_n hP j) x
  rw [OrderedField.one_mul] at h1
  exact h1

/-- **Heterogeneous `ℓ₂` Non-Expansiveness for Arbitrary Distinct Birkhoff Layers:**
    `‖(M₁ ⋯ M_L) x‖₂² ≤ ‖x‖₂²`. -/
theorem birkhoff_prod_l2_nonexpansive {n : Nat} {Ms : List (Mat K n)}
    (hMs : ∀ M ∈ Ms, DoublyStochastic M) (x : Fin n → K) :
    l2Sq (matVec (matProd Ms) x) ≤ l2Sq x :=
  birkhoff_l2_nonexpansive (birkhoff_prod_closed hMs) x

/-- **Heterogeneous Arbitrary-Depth `BvN-24` Birkhoff Preservation (`w₁, …, w_L ∈ Δ₂₃`).** -/
theorem bvn24_prod_doubly_stochastic {ws : List (Fin 24 → K)}
    (hws : ∀ w ∈ ws, (∀ k, 0 ≤ w k) ∧ sumN 24 w = 1) :
    DoublyStochastic (matProd (ws.map bvn24Mat)) := by
  apply birkhoff_prod_closed
  intro M hM
  induction ws with
  | nil => cases hM
  | cons w rest ih =>
    cases hM with
    | head _ =>
      have hw := hws w (List.Mem.head rest)
      exact bvn24_doubly_stochastic hw.1 hw.2
    | tail _ htail =>
      exact ih (fun u hu => hws u (List.Mem.tail w hu)) htail

/-- **Heterogeneous Arbitrary-Depth `BvN-24` `ℓ₂` Non-Expansiveness.** -/
theorem bvn24_prod_l2_nonexpansive {ws : List (Fin 24 → K)}
    (hws : ∀ w ∈ ws, (∀ k, 0 ≤ w k) ∧ sumN 24 w = 1) (x : Fin 4 → K) :
    l2Sq (matVec (matProd (ws.map bvn24Mat)) x) ≤ l2Sq x :=
  birkhoff_l2_nonexpansive (bvn24_prod_doubly_stochastic hws) x

end Matrices

end MHCCert
