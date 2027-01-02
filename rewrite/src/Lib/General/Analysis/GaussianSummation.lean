import Mathlib

/-!
# Gaussian summation over `ℤⁿ`

For a positive definite real `n × n` matrix `A` and real vectors `a`, `b`:

`∑_{m ∈ ℤⁿ} e^{-π (m+a)ᵀA(m+a) + 2πi b·m} = det(A)^{-1/2} ∑_{k ∈ ℤⁿ} e^{-π (k-b)ᵀA⁻¹(k-b) + 2πi a·(k-b)}`
(`New.GaussianSummation.hasSum_gaussian`; with `b = 0`, `tsum_gaussian_shift`).

Model: vectors in `ℝⁿ`, the quadratic form `Q A x = xᵀAx`, and explicit matrix algebra. The proof is
an induction on `n`. Completing the square in the first coordinate splits `Q_A` into a
one-dimensional Gaussian and the Schur complement `S = B − r rᵀ/c` (`Q_cons`), which is again
positive definite (`schur_posDef`), with `det A = c · det S` (`det_eq_corner_mul_det_schur`) and
`Q_{A⁻¹}(u₀, v) = u₀²/c + Q_{S⁻¹}(v − (u₀/c) r)` (`Q_inv_cons`). One-dimensional Poisson summation
for a shifted Gaussian (`hasSum_gaussian_one`, from Mathlib's `Complex.tsum_exp_neg_quadratic`) and
the induction hypothesis for `S` give the right side; absolute convergence justifies each exchange
of sums.

The last section differentiates the one-dimensional case in the shift to get the odd weight
`z e^{-πz²}` (`hasSum_odd`), as DirichletTheta needs.
-/

open Matrix Complex Real

namespace New.GaussianSummation

/-! ### Completing the square -/

variable {n : ℕ}

/-- The quadratic form `xᵀ A x`. -/
def Q {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (A *ᵥ x)

/-- The corner entry, the rest of the first row, and the Schur complement of a matrix on
`Fin (n + 1)`. -/
def corner (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ := A 0 0
def row (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ := fun j ↦ A 0 j.succ
noncomputable def schur (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ A i.succ j.succ - A 0 i.succ * A 0 j.succ / A 0 0

variable {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

lemma symm_apply (hA : A.IsHermitian) (i j) : A i j = A j i := by
  simpa using congrFun (congrFun hA.eq j) i

/-- `A (x₀, y)` splits into its first coordinate and the rest. -/
lemma mulVec_cons_zero (x₀ : ℝ) (y : Fin n → ℝ) :
    (A *ᵥ Fin.cons x₀ y) 0 = corner A * x₀ + row A ⬝ᵥ y := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, corner, row]

lemma mulVec_cons_succ (hA : A.IsHermitian) (x₀ : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    (A *ᵥ Fin.cons x₀ y) i.succ = row A i * x₀ + ∑ j, A i.succ j.succ * y j := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, row, symm_apply hA i.succ 0]

/-- Completing the square: `Q_A(x₀, y) = c (x₀ + r·y / c)² + Q_S(y)`. -/
lemma Q_cons (hA : A.IsHermitian) (hc : corner A ≠ 0) (x₀ : ℝ) (y : Fin n → ℝ) :
    Q A (Fin.cons x₀ y) = corner A * (x₀ + row A ⬝ᵥ y / corner A) ^ 2 + Q (schur A) y := by
  have h1 : Q A (Fin.cons x₀ y) = x₀ * (corner A * x₀ + row A ⬝ᵥ y) +
      ∑ i, y i * (row A i * x₀ + ∑ j, A i.succ j.succ * y j) := by
    rw [Q, dotProduct, Fin.sum_univ_succ, mulVec_cons_zero]
    simp [mulVec_cons_succ hA]
  have h2 : Q (schur A) y = ∑ i, y i * ∑ j, A i.succ j.succ * y j -
      (row A ⬝ᵥ y) ^ 2 / corner A := by
    simp only [Q, dotProduct, mulVec, schur, row, corner, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, pow_two, Finset.sum_mul, Finset.sum_div, mul_sub]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, h2]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  have : ∑ i, y i * (row A i * x₀) = x₀ * (row A ⬝ᵥ y) := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [this]
  field_simp
  ring


lemma corner_pos (hA : A.PosDef) : 0 < corner A := hA.diag_pos

lemma Q_pos (hA : A.PosDef) {x : Fin (n + 1) → ℝ} (hx : x ≠ 0) : 0 < Q A x := by
  simpa [Q] using (posDef_iff_dotProduct_mulVec.1 hA).2 hx

lemma schur_isHermitian (hA : A.IsHermitian) : (schur A).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, schur]
  rw [symm_apply hA j.succ i.succ]
  ring

/-- The Schur complement of a positive definite matrix is positive definite:
`Q_S(y) = Q_A(-r·y/c, y)`. -/
lemma schur_posDef (hA : A.PosDef) : (schur A).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨schur_isHermitian hA.1, fun y hy ↦ ?_⟩
  have hc := (corner_pos hA).ne'
  have h := Q_cons hA.1 hc (-(row A ⬝ᵥ y) / corner A) y
  have hne : (Fin.cons (-(row A ⬝ᵥ y) / corner A) y : Fin (n + 1) → ℝ) ≠ 0 := by
    intro h0; exact hy (funext fun i ↦ by simpa using congrFun h0 i.succ)
  have hpos := Q_pos hA hne
  rw [h, show -(row A ⬝ᵥ y) / corner A + row A ⬝ᵥ y / corner A = 0 by ring] at hpos
  simpa [Q] using hpos


/-- `det A = c · det S`: clear the first column below the corner by row operations. -/
lemma det_eq_corner_mul_det_schur (hA : A.IsHermitian) (hc : corner A ≠ 0) :
    A.det = corner A * (schur A).det := by
  classical
  have hc' : A 0 0 ≠ 0 := hc
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -(A i 0 / A 0 0) else 0
  have hL_tri : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i < j := hij
    simp only [L, of_apply, if_neg hij'.ne, if_neg ((Fin.zero_le i).trans_lt hij').ne']
  have hL : L.det = 1 := by
    rw [det_of_lowerTriangular L hL_tri]
    simp [L]
  have hM0 (j) : (L * A) 0 j = A 0 j := by
    simp [L, mul_apply, of_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero _).symm]
  have hMs (i : Fin n) (j) : (L * A) i.succ j = A i.succ j - A i.succ 0 / A 0 0 * A 0 j := by
    simp only [L, mul_apply, of_apply, Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero, Fin.succ_inj, ite_mul]
    ring
  have h_det : (L * A).det = corner A * (schur A).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have h_rest : ∀ i : Fin n, (-1) ^ (i.succ : ℕ) * (L * A) i.succ 0 *
        ((L * A).submatrix i.succ.succAbove Fin.succ).det = 0 := fun i ↦ by
      rw [hMs, show A i.succ 0 - A i.succ 0 / A 0 0 * A 0 0 = 0 by field_simp; ring]
      simp
    rw [Finset.sum_eq_zero fun i _ ↦ h_rest i, add_zero, hM0, Fin.succAbove_zero]
    simp only [Fin.val_zero, pow_zero, one_mul, corner]
    congr 2
    ext i j
    simp only [submatrix_apply, hMs, schur, symm_apply hA i.succ 0]
    ring
  rw [← h_det, det_mul, hL, one_mul]


lemma schur_mulVec_apply (y : Fin n → ℝ) (i : Fin n) :
    (schur A *ᵥ y) i = ∑ j, A i.succ j.succ * y j - row A i * (row A ⬝ᵥ y) / corner A := by
  simp only [mulVec, dotProduct, schur, row, corner, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The dual form: `Q_{A⁻¹}(u₀, v) = u₀² / c + Q_{S⁻¹}(v − (u₀ / c) r)`, checked by solving
`A w = (u₀, v)` by hand. -/
lemma Q_inv_cons (hA : A.PosDef) (u₀ : ℝ) (v : Fin n → ℝ) :
    Q A⁻¹ (Fin.cons u₀ v) = u₀ ^ 2 / corner A + Q (schur A)⁻¹ (v - (u₀ / corner A) • row A) := by
  have hc := (corner_pos hA).ne'
  have hS : IsUnit (schur A).det := (isUnit_iff_isUnit_det _).1 (schur_posDef hA).isUnit
  have hAd : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
  set v' := v - (u₀ / corner A) • row A with hv'
  set w' := (schur A)⁻¹ *ᵥ v' with hw'
  set w₀ := (u₀ - row A ⬝ᵥ w') / corner A with hw₀
  have hSw : schur A *ᵥ w' = v' := by rw [hw', mulVec_mulVec, mul_nonsing_inv _ hS, one_mulVec]
  have hAw : A *ᵥ Fin.cons w₀ w' = Fin.cons u₀ v := by
    refine funext fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i
    · rw [mulVec_cons_zero, hw₀]
      simp only [Fin.cons_zero]
      field_simp
      ring
    · rw [mulVec_cons_succ hA.1]
      have h := congrFun hSw i
      rw [schur_mulVec_apply] at h
      simp only [Fin.cons_succ]
      rw [hv', Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [hw₀]
      field_simp at h ⊢
      linear_combination h
  have h_inv : A⁻¹ *ᵥ Fin.cons u₀ v = Fin.cons w₀ w' := by
    rw [← hAw, mulVec_mulVec, nonsing_inv_mul A hAd, one_mulVec]
  have hd : (Fin.cons u₀ v : Fin (n + 1) → ℝ) ⬝ᵥ Fin.cons w₀ w' = u₀ * w₀ + v ⬝ᵥ w' := by
    simp [dotProduct, Fin.sum_univ_succ]
  rw [Q, Q, h_inv, ← hw', hd, hw₀, hv', sub_dotProduct, smul_dotProduct,
    smul_eq_mul, dotProduct_comm (row A) w']
  field_simp
  ring

/-! ### Dimension one -/

/-- The shifted Gaussian `m ↦ e^{-π c (m + α)²}` is summable over `ℤ`. -/
lemma summable_shifted_gaussian {c : ℝ} (hc : 0 < c) (α : ℝ) :
    Summable fun m : ℤ ↦ rexp (-π * c * (m + α) ^ 2) := by
  refine (HurwitzKernelBounds.summable_f_int 0 α hc).congr fun m ↦ ?_
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul]
  ring_nf

lemma norm_cexp_quad (c α β : ℝ) (m : ℤ) :
    ‖cexp (-π * c * (m + α) ^ 2 + 2 * π * I * β * m)‖ = rexp (-π * c * (m + α) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [← ofReal_intCast, ← ofReal_pow, pow_two]

/-- One-dimensional Gaussian Poisson summation with a shift `α` and a phase `β`. -/
lemma hasSum_gaussian_one {c : ℝ} (hc : 0 < c) (α β : ℝ) :
    HasSum (fun m : ℤ ↦ cexp (-π * c * (m + α) ^ 2 + 2 * π * I * β * m))
      ((√c : ℂ)⁻¹ * ∑' k : ℤ, cexp (-π * (k - β) ^ 2 / c + 2 * π * I * α * (k - β))) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h_summ : Summable fun m : ℤ ↦ cexp (-π * c * (m + α) ^ 2 + 2 * π * I * β * m) :=
    Summable.of_norm ((summable_shifted_gaussian hc α).congr fun m ↦ (norm_cexp_quad c α β m).symm)
  refine h_summ.hasSum_iff.2 ?_
  set b : ℂ := -c * α + I * β with hb
  have h_term (m : ℤ) : cexp (-π * c * (m + α) ^ 2 + 2 * π * I * β * m) =
      cexp (-π * c * α ^ 2) * cexp (-π * c * m ^ 2 + 2 * π * b * m) := by
    rw [← Complex.exp_add]; congr 1; rw [hb]; ring
  have h_re : 0 < (c : ℂ).re := by simpa using hc
  have h_sqrt : (c : ℂ) ^ (1 / 2 : ℂ) = (√c : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hc.le]; push_cast; rfl
  have h_dual (k : ℤ) : cexp (-π * c * α ^ 2) * cexp (-π / c * (k + I * b) ^ 2) =
      cexp (-π * (k - β) ^ 2 / c + 2 * π * I * α * (k - β)) := by
    rw [← Complex.exp_add]; congr 1; rw [hb]
    have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
    have h4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
    field_simp
    ring_nf
    rw [h3, h4, I_sq]
    ring
  rw [tsum_congr h_term, tsum_mul_left, Complex.tsum_exp_neg_quadratic h_re b, h_sqrt,
    ← tsum_congr h_dual, tsum_mul_left]
  ring


/-! ### The theorem in every dimension -/

/-- An integer vector as a real vector. -/
def zcast {ι : Type*} (m : ι → ℤ) : ι → ℝ := fun i ↦ m i

/-- The term `e^{-π (m+a)ᵀ A (m+a) + 2πi b·m}` of the theta series. -/
noncomputable def term {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (a b : ι → ℝ) (m : ι → ℤ) : ℂ :=
  Complex.exp (((-Real.pi * Q A (zcast m + a) : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ((b ⬝ᵥ zcast m : ℝ) : ℂ))

/-- The dual term `e^{-π (k-b)ᵀ A⁻¹ (k-b) + 2πi a·(k-b)}`. -/
noncomputable def dual {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (a b : ι → ℝ)
    (k : ι → ℤ) : ℂ :=
  Complex.exp (((-Real.pi * Q A⁻¹ (zcast k - b) : ℝ) : ℂ) +
    2 * Real.pi * Complex.I * ((a ⬝ᵥ (zcast k - b) : ℝ) : ℂ))

lemma norm_term {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (a b : ι → ℝ) (m : ι → ℤ) :
    ‖term A a b m‖ = Real.exp (-Real.pi * Q A (zcast m + a)) := by
  rw [term, Complex.norm_exp]; simp

lemma norm_dual {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (a b : ι → ℝ)
    (k : ι → ℤ) : ‖dual A a b k‖ = Real.exp (-Real.pi * Q A⁻¹ (zcast k - b)) := by
  rw [dual, Complex.norm_exp]; simp

/-- The statement proved by induction on the dimension. -/
def Statement (n : ℕ) : Prop :=
  ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.PosDef → ∀ a b : Fin n → ℝ,
    Summable (fun m : Fin n → ℤ ↦ Real.exp (-Real.pi * Q A (zcast m + a))) ∧
    HasSum (term A a b) ((Real.sqrt A.det : ℂ)⁻¹ * ∑' k, dual A a b k)

lemma statement_zero : Statement 0 := by
  intro A _ a b
  refine ⟨(hasSum_fintype _).summable, ?_⟩
  have ht (m : Fin 0 → ℤ) : term A a b m = 1 := by simp [term, Q, dotProduct]
  have hd (k : Fin 0 → ℤ) : dual A a b k = 1 := by simp [dual, Q, dotProduct]
  simp only [ht, hd, det_fin_zero, Real.sqrt_one, ofReal_one, inv_one, one_mul, tsum_const,
    Nat.card_unique, one_smul]
  have h := hasSum_fintype (term A a b)
  simpa [ht] using h

lemma zcast_cons {n : ℕ} (m₀ : ℤ) (m : Fin n → ℤ) :
    zcast (Fin.cons m₀ m : Fin (n + 1) → ℤ) = Fin.cons (m₀ : ℝ) (zcast m) := by
  funext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [zcast]

lemma cons_add_cons {n : ℕ} (x₀ y₀ : ℝ) (x y : Fin n → ℝ) :
    (Fin.cons x₀ x : Fin (n + 1) → ℝ) + Fin.cons y₀ y = Fin.cons (x₀ + y₀) (x + y) := by
  funext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

lemma cons_sub_cons {n : ℕ} (x₀ y₀ : ℝ) (x y : Fin n → ℝ) :
    (Fin.cons x₀ x : Fin (n + 1) → ℝ) - Fin.cons y₀ y = Fin.cons (x₀ - y₀) (x - y) := by
  funext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp

lemma cons_dot_cons {n : ℕ} (x₀ y₀ : ℝ) (x y : Fin n → ℝ) :
    (Fin.cons x₀ x : Fin (n + 1) → ℝ) ⬝ᵥ Fin.cons y₀ y = x₀ * y₀ + x ⬝ᵥ y := by
  simp [dotProduct, Fin.sum_univ_succ]

/-- A bound on `∑ |f|` from a closed form of `∑ f` for a nonnegative `f`. -/
lemma tsum_le_of_hasSum {ι κ : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {g : κ → ℂ} {D : ℂ}
    (h : HasSum (fun i ↦ (f i : ℂ)) (D * ∑' k, g k))
    (hg : Summable fun k ↦ ‖g k‖) : ∑' i, f i ≤ ‖D‖ * ∑' k, ‖g k‖ := by
  have h1 : ((∑' i, f i : ℝ) : ℂ) = D * ∑' k, g k := by rw [Complex.ofReal_tsum]; exact h.tsum_eq
  have h2 := congrArg norm h1
  rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hf), norm_mul] at h2
  rw [h2]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hg) (norm_nonneg _)

/-- From the theorem in dimension `n`: `∑_m e^{-π Q_A(m + a)}` is bounded independently of `a`. -/
lemma tsum_le_of_statement {n : ℕ} (ih : Statement n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (a : Fin n → ℝ) :
    ∑' m, Real.exp (-Real.pi * Q A (zcast m + a)) ≤
      (Real.sqrt A.det)⁻¹ * ∑' k, Real.exp (-Real.pi * Q A⁻¹ (zcast k)) := by
  have h := (ih A hA a 0).2
  have hterm (m : Fin n → ℤ) : term A a 0 m = ((Real.exp (-Real.pi * Q A (zcast m + a)) : ℝ) : ℂ) := by
    simp [term]
  have hs : Summable fun k ↦ ‖dual A a 0 k‖ := by
    have := (ih A⁻¹ hA.inv 0 0).1
    simpa [norm_dual] using this
  have := tsum_le_of_hasSum _ (fun m ↦ (Real.exp_pos _).le) (h.congr_fun fun m ↦ (hterm m).symm) hs
  simpa [norm_dual, abs_of_nonneg (Real.sqrt_nonneg _)] using this

/-- The one-dimensional bound: `∑_m e^{-π c (m + α)²} ≤ c^{-1/2} ∑_k e^{-π k² / c}`. -/
lemma tsum_shifted_gaussian_le {c : ℝ} (hc : 0 < c) (α : ℝ) :
    ∑' m : ℤ, Real.exp (-Real.pi * c * (m + α) ^ 2) ≤
      (Real.sqrt c)⁻¹ * ∑' k : ℤ, Real.exp (-Real.pi * c⁻¹ * (k + 0) ^ 2) := by
  have h := hasSum_gaussian_one hc α 0
  have hs : Summable fun k : ℤ ↦ ‖cexp (-π * (k - (0 : ℝ)) ^ 2 / c + 2 * π * I * α * (k - (0 : ℝ)))‖ := by
    refine (summable_shifted_gaussian (inv_pos.2 hc) 0).congr fun k ↦ ?_
    rw [Complex.norm_exp]; congr 1; simp [← ofReal_intCast, pow_two]; ring
  have h' : HasSum (fun m : ℤ ↦ ((Real.exp (-Real.pi * c * (m + α) ^ 2) : ℝ) : ℂ))
      ((√c : ℂ)⁻¹ * ∑' k : ℤ, cexp (-π * (k - (0 : ℝ)) ^ 2 / c + 2 * π * I * α * (k - (0 : ℝ)))) :=
    h.congr_fun fun m ↦ by rw [Complex.ofReal_exp]; push_cast; ring_nf
  have := tsum_le_of_hasSum _ (fun m ↦ (Real.exp_pos _).le) h' hs
  refine this.trans_eq ?_
  congr 1
  · simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.norm_exp]; congr 1; simp [← ofReal_intCast, pow_two]; ring

lemma statement_succ {n : ℕ} (ih : Statement n) : Statement (n + 1) := by
  intro A hA a b
  have hc : 0 < corner A := corner_pos hA
  have hc0 : corner A ≠ 0 := hc.ne'
  have hS : (schur A).PosDef := schur_posDef hA
  have ha : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
  have hb : b = Fin.cons (b 0) (Fin.tail b) := (Fin.cons_self_tail b).symm
  -- the shift of the first coordinate after completing the square
  let α : (Fin n → ℤ) → ℝ := fun m ↦ a 0 + row A ⬝ᵥ (zcast m + Fin.tail a) / corner A
  have hQ (m₀ : ℤ) (m : Fin n → ℤ) : Q A (zcast (Fin.cons m₀ m) + a) =
      corner A * (m₀ + α m) ^ 2 + Q (schur A) (zcast m + Fin.tail a) := by
    conv_lhs => rw [ha, zcast_cons, cons_add_cons, Q_cons hA.1 hc0]
    simp only [α]; ring
  have hdot (m₀ : ℤ) (m : Fin n → ℤ) :
      b ⬝ᵥ zcast (Fin.cons m₀ m) = b 0 * m₀ + Fin.tail b ⬝ᵥ zcast m := by
    conv_lhs => rw [hb, zcast_cons, cons_dot_cons]
  have h_split (m₀ : ℤ) (m : Fin n → ℤ) : term A a b (Fin.cons m₀ m) =
      cexp (-π * corner A * (m₀ + α m) ^ 2 + 2 * π * I * b 0 * m₀) *
        term (schur A) (Fin.tail a) (Fin.tail b) m := by
    rw [term, term, hQ, hdot, ← Complex.exp_add]; congr 1; push_cast; ring
  have h_norm_split (m₀ : ℤ) (m : Fin n → ℤ) : Real.exp (-π * Q A (zcast (Fin.cons m₀ m) + a)) =
      Real.exp (-π * corner A * (m₀ + α m) ^ 2) *
        Real.exp (-π * Q (schur A) (zcast m + Fin.tail a)) := by
    rw [hQ, ← Real.exp_add]; ring_nf
  let e : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
    (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ ↦ ℤ)
  have he (p : (Fin n → ℤ) × ℤ) : e p = Fin.cons p.2 p.1 := rfl
  -- absolute convergence
  set K : ℝ := (Real.sqrt (corner A))⁻¹ * ∑' k : ℤ, Real.exp (-π * (corner A)⁻¹ * (k + 0) ^ 2)
  have h_abs : Summable fun m : Fin (n + 1) → ℤ ↦ Real.exp (-π * Q A (zcast m + a)) := by
    refine (e.summable_iff).1 ?_
    refine (summable_prod_of_nonneg fun _ ↦ (Real.exp_pos _).le).2 ⟨fun m ↦ ?_, ?_⟩
    · simp only [Function.comp_apply, he, h_norm_split]
      exact (summable_shifted_gaussian hc (α m)).mul_right _
    · refine ((ih _ hS (Fin.tail a) 0).1.mul_left K).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le) fun m ↦ ?_
      simp only [Function.comp_apply, he, h_norm_split]
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (tsum_shifted_gaussian_le hc (α m)) (Real.exp_pos _).le
  refine ⟨h_abs, ?_⟩
  have h_summ : Summable (term A a b) := Summable.of_norm (by simpa [norm_term] using h_abs)
  refine h_summ.hasSum_iff.2 ?_
  -- one-dimensional Poisson summation in the first coordinate
  let D : (Fin n → ℤ) → ℤ → ℂ := fun m k ↦
    cexp (-π * (k - b 0) ^ 2 / corner A + 2 * π * I * α m * (k - b 0))
  have h_inner (m : Fin n → ℤ) : ∑' m₀ : ℤ, term A a b (Fin.cons m₀ m) =
      ∑' k : ℤ, (√(corner A) : ℂ)⁻¹ * D m k * term (schur A) (Fin.tail a) (Fin.tail b) m := by
    simp only [h_split, tsum_mul_right, (hasSum_gaussian_one hc (α m) (b 0)).tsum_eq,
      tsum_mul_left, D]
  have h_normD (m : Fin n → ℤ) (k : ℤ) :
      ‖D m k‖ = Real.exp (-π * (corner A)⁻¹ * (k + -b 0) ^ 2) := by
    simp only [D, Complex.norm_exp]; congr 1; simp [← ofReal_intCast, pow_two]; ring
  -- the new phase after completing the square
  let b₂ : ℤ → Fin n → ℝ := fun k ↦ Fin.tail b + ((k - b 0) / corner A) • row A
  let P : ℤ → ℂ := fun k ↦ (√(corner A) : ℂ)⁻¹ *
    cexp (-π * (k - b 0) ^ 2 / corner A + 2 * π * I * a 0 * (k - b 0) +
      2 * π * I * ((k - b 0) / corner A) * (row A ⬝ᵥ Fin.tail a))
  have h_G (m : Fin n → ℤ) (k : ℤ) :
      (√(corner A) : ℂ)⁻¹ * D m k * term (schur A) (Fin.tail a) (Fin.tail b) m =
        P k * term (schur A) (Fin.tail a) (b₂ k) m := by
    simp only [D, P, term, b₂, α, mul_assoc, ← Complex.exp_add]
    congr 2
    rw [dotProduct_add, add_dotProduct, smul_dotProduct, smul_eq_mul]
    push_cast
    field_simp
    ring
  -- the dual terms of `A` split the same way
  have h_dual (k₀ : ℤ) (k : Fin n → ℤ) :
      cexp (-π * (k₀ - b 0) ^ 2 / corner A + 2 * π * I * a 0 * (k₀ - b 0) +
        2 * π * I * ((k₀ - b 0) / corner A) * (row A ⬝ᵥ Fin.tail a)) *
        dual (schur A) (Fin.tail a) (b₂ k₀) k = dual A a b (Fin.cons k₀ k) := by
    have h1 : zcast (Fin.cons k₀ k) - b = Fin.cons ((k₀ : ℝ) - b 0) (zcast k - Fin.tail b) := by
      conv_lhs => rw [hb, zcast_cons, cons_sub_cons]
    have h2 : zcast k - Fin.tail b - ((k₀ - b 0) / corner A) • row A = zcast k - b₂ k₀ := by
      simp only [b₂]; abel
    rw [dual, dual, h1, Q_inv_cons hA, h2, ← Complex.exp_add]
    congr 1
    conv_rhs => rw [ha, cons_dot_cons]
    simp only [b₂, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (Fin.tail a) (row A)]
    push_cast
    ring
  -- summability needed to exchange the sums
  have h_gauss_dual : Summable fun k : ℤ ↦ Real.exp (-π * (corner A)⁻¹ * (k + -b 0) ^ 2) :=
    summable_shifted_gaussian (inv_pos.2 hc) _
  have h_G_summ : Summable (Function.uncurry fun (m : Fin n → ℤ) (k : ℤ) ↦
      (√(corner A) : ℂ)⁻¹ * D m k * term (schur A) (Fin.tail a) (Fin.tail b) m) := by
    refine Summable.of_norm ?_
    have := ((ih _ hS (Fin.tail a) 0).1.mul_of_nonneg h_gauss_dual
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).mul_left (√(corner A))⁻¹
    refine this.congr fun ⟨m, k⟩ ↦ ?_
    simp only [Function.uncurry_apply_pair, norm_mul, norm_inv, h_normD, norm_term,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), add_zero]
    ring
  let e₂ : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv fun _ ↦ ℤ
  have he₂ (p : ℤ × (Fin n → ℤ)) : e₂ p = Fin.cons p.1 p.2 := rfl
  have h_dual_summ : Summable (dual A a b ∘ e₂) := by
    refine Summable.of_norm ?_
    have hnorm (p : ℤ × (Fin n → ℤ)) : ‖(dual A a b ∘ e₂) p‖ =
        Real.exp (-π * (corner A)⁻¹ * (p.1 + -b 0) ^ 2) *
          Real.exp (-π * Q (schur A)⁻¹ (zcast p.2 + -b₂ p.1)) := by
      rw [Function.comp_apply, he₂, ← h_dual, norm_mul, norm_dual, Complex.norm_exp,
        ← Real.exp_add, ← Real.exp_add, sub_eq_add_neg (zcast p.2)]
      congr 1
      simp [← ofReal_intCast, pow_two]
      ring
    simp only [hnorm]
    refine (summable_prod_of_nonneg fun _ ↦ by positivity).2 ⟨fun k₀ ↦ ?_, ?_⟩
    · exact ((ih _ hS.inv (-b₂ k₀) 0).1.mul_left
        (Real.exp (-π * (corner A)⁻¹ * (k₀ + -b 0) ^ 2))).congr fun k ↦ by simp
    · refine (h_gauss_dual.mul_right ((Real.sqrt (schur A)⁻¹.det)⁻¹ *
        ∑' k, Real.exp (-π * Q (schur A)⁻¹⁻¹ (zcast k)))).of_nonneg_of_le
        (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) fun k₀ ↦ ?_
      show ∑' k, Real.exp (-π * (corner A)⁻¹ * (k₀ + -b 0) ^ 2) *
        Real.exp (-π * Q (schur A)⁻¹ (zcast k + -b₂ k₀)) ≤ _
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (tsum_le_of_statement ih hS.inv _) (Real.exp_pos _).le
  -- the constant
  have h_const : ((√A.det : ℝ) : ℂ)⁻¹ = (√(corner A) : ℂ)⁻¹ * (√(schur A).det : ℂ)⁻¹ := by
    rw [det_eq_corner_mul_det_schur hA.1 hc0, Real.sqrt_mul hc.le, ofReal_mul, mul_inv]
  -- assemble
  calc ∑' m, term A a b m
      = ∑' p, term A a b (e p) := (e.tsum_eq _).symm
    _ = ∑' m, ∑' m₀, term A a b (Fin.cons m₀ m) := ((e.summable_iff).2 h_summ).tsum_prod
    _ = ∑' m, ∑' k, (√(corner A) : ℂ)⁻¹ * D m k * term (schur A) (Fin.tail a) (Fin.tail b) m :=
        tsum_congr h_inner
    _ = ∑' k, ∑' m, (√(corner A) : ℂ)⁻¹ * D m k * term (schur A) (Fin.tail a) (Fin.tail b) m :=
        h_G_summ.tsum_comm.symm
    _ = ∑' k, P k * ((√(schur A).det : ℂ)⁻¹ * ∑' k', dual (schur A) (Fin.tail a) (b₂ k) k') := by
        refine tsum_congr fun k ↦ ?_
        simp only [h_G, tsum_mul_left, ((ih _ hS (Fin.tail a) (b₂ k)).2).tsum_eq]
    _ = ((√A.det : ℝ) : ℂ)⁻¹ * ∑' k, ∑' k', dual A a b (Fin.cons k k') := by
        have h_k (k : ℤ) : P k * ((√(schur A).det : ℂ)⁻¹ * ∑' k', dual (schur A) (Fin.tail a) (b₂ k) k')
            = ((√(corner A) : ℂ)⁻¹ * (√(schur A).det : ℂ)⁻¹) *
              ∑' k', dual A a b (Fin.cons k k') := by
          rw [← tsum_congr (h_dual k), tsum_mul_left]
          simp only [P]
          ring
        rw [tsum_congr h_k, tsum_mul_left, h_const]
    _ = ((√A.det : ℝ) : ℂ)⁻¹ * ∑' k, dual A a b k := by
        congr 1
        exact h_dual_summ.tsum_prod.symm.trans (e₂.tsum_eq (dual A a b))

theorem statement (n : ℕ) : Statement n := by
  induction n with
  | zero => exact statement_zero
  | succ n ih => exact statement_succ ih

/-- **Gaussian summation over `ℤⁿ`.** For a positive definite real matrix `A` and real vectors
`a`, `b`: `∑_m e^{-π (m+a)ᵀA(m+a) + 2πi b·m} = det(A)^{-1/2} ∑_k e^{-π (k-b)ᵀA⁻¹(k-b) + 2πi a·(k-b)}`,
and the left side converges absolutely. -/
theorem hasSum_gaussian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (a b : Fin n → ℝ) :
    HasSum (term A a b) ((Real.sqrt A.det : ℂ)⁻¹ * ∑' k, dual A a b k) :=
  (statement n A hA a b).2

theorem summable_gaussian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (a : Fin n → ℝ) :
    Summable fun m : Fin n → ℤ ↦ Real.exp (-Real.pi * Q A (zcast m + a)) :=
  (statement n A hA a 0).1

/-- The statement of task T2: `∑_m e^{-π (m+a)ᵀA(m+a)} = det(A)^{-1/2} ∑_m e^{-π mᵀA⁻¹m + 2πi m·a}`. -/
theorem tsum_gaussian_shift {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (a : Fin n → ℝ) :
    ∑' m : Fin n → ℤ, Complex.exp (-Real.pi * Q A (zcast m + a)) =
      (Real.sqrt A.det : ℂ)⁻¹ * ∑' m : Fin n → ℤ,
        Complex.exp (-Real.pi * Q A⁻¹ (zcast m) + 2 * Real.pi * Complex.I * (zcast m ⬝ᵥ a)) := by
  have h := (hasSum_gaussian hA a 0).tsum_eq
  simp only [term, dual, sub_zero, zero_dotProduct, Complex.ofReal_zero, mul_zero, add_zero,
    dotProduct_comm a] at h
  push_cast at h
  exact h

/-! ### Dimension one, with polynomial weights: the Hurwitz form used by DirichletTheta -/

/-- `|x| e^{-s x²} ≤ (2/s)^{1/2}·e^{-s x²/2}`, from `|x| ≤ 1 + x² ≤ e^{x²}`. -/
lemma abs_mul_exp_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    |x| * Real.exp (-s * x ^ 2) ≤ √(2 / s) * Real.exp (-s * x ^ 2 / 2) := by
  have hk : 0 < √(s / 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : |x * √(s / 2)| ≤ Real.exp ((x * √(s / 2)) ^ 2) := by
    have h := Real.add_one_le_exp ((x * √(s / 2)) ^ 2)
    nlinarith [abs_nonneg (x * √(s / 2)), sq_abs (x * √(s / 2))]
  have h2 : (x * √(s / 2)) ^ 2 = s * x ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [h2, abs_mul, abs_of_pos hk] at h1
  have h3 : |x| ≤ Real.exp (s * x ^ 2 / 2) / √(s / 2) := (le_div_iff₀ hk).2 h1
  have h4 : √(2 / s) = (√(s / 2))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  calc |x| * Real.exp (-s * x ^ 2)
      ≤ Real.exp (s * x ^ 2 / 2) / √(s / 2) * Real.exp (-s * x ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = √(2 / s) * Real.exp (-s * x ^ 2 / 2) := by
        rw [h4, div_eq_inv_mul, mul_assoc, ← Real.exp_add]; ring_nf

/-- Near `a`, the terms `|m + y| e^{-π c (m + y)²}` have a summable bound. -/
lemma abs_mul_exp_le_near {c : ℝ} (hc : 0 < c) (a y : ℝ) (hy : |y - a| < 1) (m : ℤ) :
    |m + y| * Real.exp (-π * c * (m + y) ^ 2) ≤
      √(2 / (π * c)) * Real.exp (π * c / 2) * Real.exp (-π * (c / 4) * (m + a) ^ 2) := by
  have hpc : 0 < π * c := by positivity
  rw [show -π * c * ((m : ℝ) + y) ^ 2 = -(π * c) * (m + y) ^ 2 by ring]
  refine (abs_mul_exp_le hpc (m + y)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [← Real.exp_add, Real.exp_le_exp]
  have hsq : (y - a) ^ 2 < 1 := by
    have := abs_lt.1 hy; nlinarith
  have key : (m + a) ^ 2 / 2 - (y - a) ^ 2 ≤ (m + y) ^ 2 := by
    nlinarith [sq_nonneg ((m + a) + 2 * (y - a))]
  nlinarith [mul_pos Real.pi_pos hc]


/-- Termwise derivative in the shift: `d/da ∑_m e^{-πc(m+a)²} = ∑_m -2πc(m+a) e^{-πc(m+a)²}`. -/
lemma hasDerivAt_tsum_shift {c : ℝ} (hc : 0 < c) (a : ℝ) :
    HasDerivAt (fun y ↦ ∑' m : ℤ, Real.exp (-π * c * (m + y) ^ 2))
      (∑' m : ℤ, -2 * π * c * (m + a) * Real.exp (-π * c * (m + a) ^ 2)) a := by
  set B := √(2 / (π * c)) * Real.exp (π * c / 2)
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (a - 1) (a + 1)) (y₀ := a) (y := a)
    (g := fun (m : ℤ) (y : ℝ) ↦ Real.exp (-π * c * (m + y) ^ 2))
    (g' := fun (m : ℤ) (y : ℝ) ↦ -2 * π * c * (m + y) * Real.exp (-π * c * (m + y) ^ 2))
    (u := fun m : ℤ ↦ 2 * π * c * (B * Real.exp (-π * (c / 4) * (m + a) ^ 2)))
    ((summable_shifted_gaussian (by positivity) a).mul_left _ |>.mul_left _)
    isOpen_Ioo isPreconnected_Ioo (fun m y _ ↦ ?_) (fun m y hy ↦ ?_)
    (by simp) (summable_shifted_gaussian hc a) (by simp)
  · have h := ((((hasDerivAt_id y).const_add (m : ℝ)).pow 2).const_mul (-π * c)).exp
    convert h using 1
    · funext x; simp
    · simp only [Pi.pow_apply, id]; ring
  · have hy' : |y - a| < 1 := abs_sub_lt_iff.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h := abs_mul_exp_le_near hc a y hy' m
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonpos (by nlinarith [Real.pi_pos] : -2 * π * c ≤ 0)]
    calc -(-2 * π * c) * |↑m + y| * Real.exp (-π * c * (↑m + y) ^ 2)
        = 2 * π * c * (|↑m + y| * Real.exp (-π * c * (↑m + y) ^ 2)) := by ring
      _ ≤ 2 * π * c * (B * Real.exp (-π * (c / 4) * (m + a) ^ 2)) := by
        gcongr

/-- Termwise derivative of the dual side. -/
lemma hasDerivAt_tsum_dual {c : ℝ} (hc : 0 < c) (a : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∑' k : ℤ, ((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) * cexp (2 * π * I * y * k))
      (∑' k : ℤ, ((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) * (2 * π * I * k) *
        cexp (2 * π * I * a * k)) a := by
  have hu : Summable fun k : ℤ ↦ 2 * π * (|(k : ℝ) + 0| ^ 1 * Real.exp (-π * ((k : ℝ) + 0) ^ 2 * c⁻¹)) :=
    (HurwitzKernelBounds.summable_f_int 1 0 (inv_pos.2 hc)).mul_left _
  refine hasDerivAt_tsum (y₀ := 0)
    (g := fun (k : ℤ) (y : ℝ) ↦ ((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) * cexp (2 * π * I * y * k))
    (g' := fun (k : ℤ) (y : ℝ) ↦ ((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) * (2 * π * I * k) *
      cexp (2 * π * I * y * k)) hu (fun k y ↦ ?_) (fun k y ↦ ?_) ?_ a
  · have h1 : HasDerivAt (fun y : ℝ ↦ (2 * π * I * k : ℂ) * (y : ℂ)) (2 * π * I * k) y := by
      simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (2 * π * I * k : ℂ)
    have h2 := (h1.cexp).const_mul (((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ))
    convert h2 using 1
    · funext y; congr 2; ring
    · rw [show (2 * π * I * y * k : ℂ) = 2 * π * I * k * y by ring]; ring
  · rw [norm_mul, norm_mul, Complex.norm_exp]
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, add_zero, pow_one]
    have : (2 * π * I * y * k : ℂ).re = 0 := by simp
    rw [this, Real.exp_zero, mul_one]
    have h2 : ‖(2 * π * I * k : ℂ)‖ = 2 * π * |(k : ℝ)| := by
      simp [abs_of_pos Real.pi_pos]
    rw [h2, show -π * (k : ℝ) ^ 2 * c⁻¹ = -π * k ^ 2 / c by ring]
    ring_nf; rfl
  · refine Summable.of_norm ((summable_shifted_gaussian (inv_pos.2 hc) 0).congr fun k ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
    simp only [add_zero]
    have : (2 * π * I * ((0 : ℝ) : ℂ) * k).re = 0 := by simp
    rw [this, Real.exp_zero, mul_one]
    ring_nf


lemma summable_dual_one {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable fun k : ℤ ↦ cexp (2 * π * I * a * k) * ((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) := by
  refine Summable.of_norm ((summable_shifted_gaussian (inv_pos.2 hc) 0).congr fun k ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
  have : (2 * π * I * (a : ℂ) * k).re = 0 := by simp
  rw [this, Real.exp_zero, one_mul]
  ring_nf

lemma summable_dual_one_odd {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable fun k : ℤ ↦ cexp (2 * π * I * a * k) * ((k * Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) := by
  refine Summable.of_norm ((HurwitzKernelBounds.summable_f_int 1 0 (inv_pos.2 hc)).congr fun k ↦ ?_)
  rw [norm_mul, Complex.norm_real, Complex.norm_exp, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have : (2 * π * I * (a : ℂ) * k).re = 0 := by simp
  rw [this, Real.exp_zero, one_mul]
  simp only [HurwitzKernelBounds.f_int, add_zero, pow_one]
  ring_nf

/-- The even case in Hurwitz form: `∑_k e(ak) e^{-πk²/c} = √c ∑_m e^{-πc(m+a)²}`. -/
lemma hasSum_even {c : ℝ} (hc : 0 < c) (a : ℝ) :
    HasSum (fun m : ℤ ↦ Real.exp (-π * c * (m + a) ^ 2))
        (∑' m : ℤ, Real.exp (-π * c * (m + a) ^ 2)) ∧
      HasSum (fun k : ℤ ↦ cexp (2 * π * I * a * k) * ((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ))
        (√c * ∑' m : ℤ, Real.exp (-π * c * (m + a) ^ 2)) := by
  refine ⟨(summable_shifted_gaussian hc a).hasSum, ?_⟩
  have h := (hasSum_gaussian_one hc a 0).tsum_eq
  have hsq : (√c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  have hL : ∑' m : ℤ, cexp (-π * c * (m + a) ^ 2 + 2 * π * I * ((0 : ℝ) : ℂ) * m) =
      ((∑' m : ℤ, Real.exp (-π * c * (m + a) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun m ↦ ?_
    rw [Complex.ofReal_exp]; push_cast; ring_nf
  have hR : ∑' k : ℤ, cexp (-π * (k - ((0 : ℝ) : ℂ)) ^ 2 / c + 2 * π * I * a * (k - ((0 : ℝ) : ℂ))) =
      ∑' k : ℤ, cexp (2 * π * I * a * k) * ((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) := by
    refine tsum_congr fun k ↦ ?_
    rw [Complex.ofReal_exp, ← Complex.exp_add]; push_cast; ring_nf
  rw [hL, hR] at h
  have h2 : ∑' k : ℤ, cexp (2 * π * I * a * k) * ((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) =
      √c * ∑' m : ℤ, Real.exp (-π * c * (m + a) ^ 2) := by
    rw [h]; field_simp
  rw [← h2]
  exact (summable_dual_one hc a).hasSum

/-- The odd case, by differentiating the even case in the shift `a`:
`∑_k e(ak) k e^{-πk²/c} = i c √c ∑_m (m + a) e^{-πc(m+a)²}`. -/
lemma hasSum_odd {c : ℝ} (hc : 0 < c) (a : ℝ) :
    HasSum (fun m : ℤ ↦ (m + a) * Real.exp (-π * c * (m + a) ^ 2))
        (∑' m : ℤ, (m + a) * Real.exp (-π * c * (m + a) ^ 2)) ∧
      HasSum (fun k : ℤ ↦ cexp (2 * π * I * a * k) * ((k * Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ))
        (I * c * √c * ∑' m : ℤ, (m + a) * Real.exp (-π * c * (m + a) ^ 2)) := by
  have h_summ_o : Summable fun m : ℤ ↦ (m + a) * Real.exp (-π * c * (m + a) ^ 2) := by
    refine Summable.of_norm ((HurwitzKernelBounds.summable_f_int 1 a hc).congr fun m ↦ ?_)
    simp only [HurwitzKernelBounds.f_int, pow_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    ring_nf
  refine ⟨h_summ_o.hasSum, ?_⟩
  -- the even identity holds for every shift `y`
  have h_fun : (fun y : ℝ ↦ ((∑' m : ℤ, Real.exp (-π * c * (m + y) ^ 2) : ℝ) : ℂ) * √c) =
      fun y : ℝ ↦ ∑' k : ℤ, ((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) * cexp (2 * π * I * y * k) := by
    funext y
    rw [mul_comm, ← (hasSum_even hc y).2.tsum_eq]
    exact tsum_congr fun k ↦ by ring_nf
  have hF := ((hasDerivAt_tsum_shift hc a).ofReal_comp).mul_const (√c : ℂ)
  have hG := hasDerivAt_tsum_dual hc a
  rw [← h_fun] at hG
  have h_eq := hF.unique hG
  -- read off the two derivatives
  have h_F' : ∑' m : ℤ, -2 * π * c * (m + a) * Real.exp (-π * c * (m + a) ^ 2) =
      -2 * π * c * ∑' m : ℤ, (m + a) * Real.exp (-π * c * (m + a) ^ 2) := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  have h_G' : ∑' k : ℤ, ((Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) * (2 * π * I * k) *
      cexp (2 * π * I * a * k) = 2 * π * I *
        ∑' k : ℤ, cexp (2 * π * I * a * k) * ((k * Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; push_cast; ring
  rw [h_F', h_G'] at h_eq
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  set T : ℝ := ∑' m : ℤ, (m + a) * Real.exp (-π * c * (m + a) ^ 2) with hT
  have h_val : ∑' k : ℤ, cexp (2 * π * I * a * k) * ((k * Real.exp (-π * k ^ 2 / c) : ℝ) : ℂ) =
      I * c * √c * T := by
    have h3 : (2 * π * I : ℂ) * (I * c * √c * (T : ℂ)) = ((-2 * π * c * T : ℝ) : ℂ) * √c := by
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    exact mul_left_cancel₀ hpi (h_eq.symm.trans h3.symm)
  rw [← h_val]
  exact (summable_dual_one_odd hc a).hasSum

end New.GaussianSummation
