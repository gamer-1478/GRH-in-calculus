import Lib.DiscreteSeries.FlenstedJensen.Defs
import Lib.Shimura.ComplexTheta.AppellHumbertData

/-!
# Matrices near the identity

Calculus on matrix entries. Jacobi's formula is the product rule on the Leibniz expansion.
`det (exp M) = exp (tr M)` is the limit `f(1/n)^n → e^{f'(0)}` for `f t = det (exp (t M))`.
The logarithm is `∫₀¹ (1 + sX)⁻¹ X ds`. Norms are Hilbert–Schmidt (Euclidean length of the entries).
-/

noncomputable section

/-! ## Jacobi's formula for the derivative of the determinant -/

/-- Jacobi's formula at the identity: in the Leibniz expansion only the identity permutation has a
term of first order. -/
lemma New.hasDerivAt_det_of_eq_one {n : Type*} [Fintype n] [DecidableEq n] {γ : ℝ → Matrix n n ℂ}
    {Y : Matrix n n ℂ} {s : ℝ} (hγ_one : γ s = 1) (hγ_deriv : HasDerivAt γ Y s) :
    HasDerivAt (fun t : ℝ ↦ (γ t).det) Y.trace s := by
  have entry : ∀ i j : n, HasDerivAt (fun t ↦ γ t i j) (Y i j) s := by
    intro i j
    let L : Matrix n n ℂ →L[ℝ] ℂ :=
      ⟨Matrix.entryLinearMap ℝ ℂ i j, continuous_id.matrix_elem i j⟩
    exact L.hasFDerivAt.comp_hasDerivAt s hγ_deriv
  let D : Equiv.Perm n → ℂ := fun σ ↦
    ∑ i, (∏ j ∈ Finset.univ.erase i, (1 : Matrix n n ℂ) (σ j) j) * Y (σ i) i
  have term : ∀ σ : Equiv.Perm n, HasDerivAt (fun t ↦ ∏ i, γ t (σ i) i) (D σ) s := by
    intro σ
    have h := HasDerivAt.fun_finset_prod (u := Finset.univ) fun i _ ↦ entry (σ i) i
    simpa only [hγ_one, smul_eq_mul] using h
  have other : ∀ σ : Equiv.Perm n, σ ≠ 1 → D σ = 0 := by
    intro σ hσ
    obtain ⟨a, ha⟩ : ∃ a, σ a ≠ a := by
      by_contra! h
      exact hσ (Equiv.ext h)
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨j, hj, hji⟩ : ∃ j, σ j ≠ j ∧ j ≠ i := by
      by_cases hai : a = i
      · exact ⟨σ a, fun h ↦ ha (σ.injective h), hai ▸ ha⟩
      · exact ⟨a, ha, hai⟩
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
      (Matrix.one_apply_ne hj), zero_mul]
  have id_term : D 1 = Y.trace := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.diag_apply]
  have total : HasDerivAt
      (fun t ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, γ t (σ i) i)
      (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * D σ) s :=
    HasDerivAt.fun_sum fun σ _ ↦ (term σ).const_mul _
  have value : ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * D σ = Y.trace := by
    rw [Finset.sum_eq_single 1 (fun σ _ hσ ↦ by rw [other σ hσ, mul_zero]) (by simp), id_term]
    simp
  have fn : (fun t ↦ (γ t).det)
      = fun t ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, γ t (σ i) i :=
    funext fun t ↦ Matrix.det_apply' _
  rw [fn, ← value]
  exact total

/-! ## Matrices near the identity in the Hilbert–Schmidt norm -/

section FrobeniusNormTools

open Matrix Finset Norms.Frobenius Complex intervalIntegral ComplexConjugate Filter Topology

namespace New.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {P X Y : Matrix n n ℂ} {ρ : ℝ}

/-- An integral weight as a diagonal matrix. -/
@[simp] abbrev intDiagonal (w : n → ℤ) : Matrix n n ℂ := diagonal fun i ↦ (w i : ℂ)

lemma frobenius_norm_sq_eq_sum : ‖X‖ ^ 2 = ∑ i : n, ∑ j : n, ‖X i j‖ ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ i : n, ∑ j : n, ‖X i j‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [frobenius_norm_def]
  simp only [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt h0]

/-- Cauchy–Schwarz over the `n²` entries. -/
lemma norm_trace_mul_le_norm_mul_norm (X Y : Matrix n n ℂ) : ‖(X * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  have tri : ‖(X * Y).trace‖ ≤ ∑ p : n × n, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
    rw [Fintype.sum_prod_type]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ ?_)
    exact norm_mul _ _
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun p : n × n ↦ ‖X p.1 p.2‖) fun p ↦ ‖Y p.2 p.1‖
  have hX : ∑ p : n × n, ‖X p.1 p.2‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
  have hY : ∑ p : n × n, ‖Y p.2 p.1‖ ^ 2 = ‖Y‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type, sum_comm]
  rw [hX, hY, ← mul_pow] at cs
  exact tri.trans (le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) cs)

lemma norm_trace_mul_le {X Y : Matrix n n ℂ} {ρ σ : ℝ} (hX : ‖X‖ ≤ ρ) (hY : ‖Y‖ ≤ σ) :
    ‖(X * Y).trace‖ ≤ ρ * σ :=
  (norm_trace_mul_le_norm_mul_norm X Y).trans
    (mul_le_mul hX hY (norm_nonneg _) ((norm_nonneg X).trans hX))

lemma trace_star_mul_self_eq_norm_sq : (Xᴴ * X).trace = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rw [frobenius_norm_sq_eq_sum, sum_comm]
  push_cast
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  exact Complex.conj_mul' _

/-- Left multiplication by a unitary matrix preserves lengths. -/
lemma frobenius_norm_mul_of_unitary (hX : Xᴴ * X = 1) (Y : Matrix n n ℂ) : ‖X * Y‖ = ‖Y‖ := by
  have gram : (X * Y)ᴴ * (X * Y) = Yᴴ * Y := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, hX, Matrix.one_mul]
  have h := congrArg Matrix.trace gram
  rw [trace_star_mul_self_eq_norm_sq, trace_star_mul_self_eq_norm_sq, ofReal_inj] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

lemma norm_smul_le_of_le_one {X : Matrix n n ℂ} {σ : ℝ} (ρ : ℝ) (hX : ‖X‖ ≤ σ)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : ‖ρ • X‖ ≤ σ := by
  rw [norm_smul, Real.norm_of_nonneg hρ.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hρ.2).trans hX

/-- A kernel vector of `1 + X` satisfies `v = -X v`, impossible for a contraction `X`. -/
lemma det_one_add_ne_zero (hX : ‖X‖ < 1) : (1 + X).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  set V : Matrix n (Fin 1) ℂ := replicateCol (Fin 1) v with hV
  have fixed : V = -(X * V) := by
    ext i j
    have hi := congrFun h0 i
    rw [add_mulVec, one_mulVec, Pi.add_apply, Pi.zero_apply] at hi
    exact eq_neg_of_add_eq_zero_left hi
  have le : ‖V‖ ≤ ‖X‖ * ‖V‖ := by
    conv_lhs => rw [fixed]
    rw [norm_neg]
    exact frobenius_norm_mul _ _
  have pos : 0 < ‖V‖ := norm_pos_iff.2 fun h ↦ hv (funext fun i ↦ by
    simpa [hV] using congrFun₂ h i 0)
  exact (mul_lt_of_lt_one_left pos hX).not_ge le

lemma one_add_mul_inv_one_add (hX : ‖X‖ < 1) : (1 + X) * (1 + X)⁻¹ = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_one_add_ne_zero hX))

lemma inv_one_add_mul_one_add (hX : ‖X‖ < 1) : (1 + X)⁻¹ * (1 + X) = 1 :=
  nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_one_add_ne_zero hX))

/-- A solution of `V = U - T V` with `‖T‖ ≤ 1/2` is at most twice `U`. -/
lemma norm_le_two_mul_of_fixed {V U T : Matrix n n ℂ} (h : V + T * V = U) (hT : ‖T‖ ≤ 2⁻¹) :
    ‖V‖ ≤ 2 * ‖U‖ := by
  have e : V = U - T * V := eq_sub_of_add_eq h
  have h1 : ‖V‖ ≤ ‖U‖ + 2⁻¹ * ‖V‖ := by
    calc ‖V‖ = ‖U - T * V‖ := congrArg norm e
      _ ≤ ‖U‖ + ‖T‖ * ‖V‖ := (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))
      _ ≤ ‖U‖ + 2⁻¹ * ‖V‖ := by gcongr
  linarith

lemma norm_inv_one_add_sub_one_le (hX : ‖X‖ ≤ 2⁻¹) : ‖(1 + X)⁻¹ - 1‖ ≤ 2 * ‖X‖ := by
  have h := one_add_mul_inv_one_add (hX.trans_lt (by norm_num))
  have fixed : ((1 + X)⁻¹ - 1) + X * ((1 + X)⁻¹ - 1) = -X := by
    rw [Matrix.add_mul, Matrix.one_mul] at h
    have hx : X * (1 + X)⁻¹ = 1 - (1 + X)⁻¹ := eq_sub_of_add_eq' h
    rw [Matrix.mul_sub, Matrix.mul_one, hx]
    abel
  simpa using norm_le_two_mul_of_fixed fixed hX

/-- The logarithm of `1 + X`, as the integral of `(1 + s • X)⁻¹ * X` over `[0, 1]`. -/
def logOneAdd (X : Matrix n n ℂ) : Matrix n n ℂ := ∫ s : ℝ in 0..1, (1 + s • X)⁻¹ * X

lemma det_one_add_smul_ne_zero (hX : ‖X‖ ≤ 2⁻¹) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 + s • X).det ≠ 0 :=
  det_one_add_ne_zero ((norm_smul_le_of_le_one s hX hs).trans_lt (by norm_num))

lemma continuousAt_inv_one_add_smul_mul (hX : ‖X‖ ≤ 2⁻¹) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (fun t : ℝ ↦ (1 + t • X)⁻¹ * X) s := by
  have inv : ContinuousAt Inv.inv (1 + s • X) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (det_one_add_smul_ne_zero hX hs)
  have line : ContinuousAt (fun t : ℝ ↦ 1 + t • X) s := by fun_prop
  exact (ContinuousAt.comp (f := fun t : ℝ ↦ 1 + t • X) inv line).mul continuousAt_const

lemma continuousOn_inv_one_add_smul_mul (hX : ‖X‖ ≤ 2⁻¹) :
    ContinuousOn (fun s : ℝ ↦ (1 + s • X)⁻¹ * X) (Set.uIcc 0 1) := by
  intro s hs
  rw [Set.uIcc_of_le zero_le_one] at hs
  exact (continuousAt_inv_one_add_smul_mul hX hs).continuousWithinAt

/-- The fundamental theorem of calculus for the logarithm integral. -/
lemma hasDerivAt_integral_inv_one_add_smul_mul (hX : ‖X‖ ≤ 2⁻¹) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ ∫ u : ℝ in 0..t, (1 + u • X)⁻¹ * X) ((1 + s • X)⁻¹ * X) s := by
  have isOpen : IsOpen {u : ℝ | (1 + u • X).det ≠ 0} := by
    have c : Continuous fun u : ℝ ↦ (1 + u • X).det :=
      (show Continuous fun u : ℝ ↦ 1 + u • X by fun_prop).matrix_det
    exact isOpen_ne_fun c continuous_const
  have cont : ContinuousOn (fun u : ℝ ↦ (1 + u • X)⁻¹ * X) {u : ℝ | (1 + u • X).det ≠ 0} := by
    intro u hu
    have inv : ContinuousAt Inv.inv (1 + u • X) := by
      refine continuousAt_matrix_inv _ ?_
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hu
    have line : ContinuousAt (fun t : ℝ ↦ 1 + t • X) u := by fun_prop
    exact ((ContinuousAt.comp (f := fun t : ℝ ↦ 1 + t • X) inv line).mul
      continuousAt_const).continuousWithinAt
  refine integral_hasDerivAt_right ?_
    (cont.stronglyMeasurableAtFilter isOpen s (det_one_add_smul_ne_zero hX hs))
    (continuousAt_inv_one_add_smul_mul hX hs)
  refine ((continuousOn_inv_one_add_smul_mul hX).mono
    (Set.uIcc_subset_uIcc_left ?_)).intervalIntegrable
  rwa [Set.uIcc_of_le zero_le_one]

lemma commute_inv_one_add_smul (hY : Commute Y X) (s : ℝ) : Commute Y (1 + s • X)⁻¹ := by
  have h : Commute Y (1 + s • X) := (Commute.one_right Y).add_right (hY.smul_right s)
  by_cases hA : IsUnit (1 + s • X).det
  · set A := 1 + s • X
    have l : A⁻¹ * A = 1 := nonsing_inv_mul _ hA
    have r : A * A⁻¹ = 1 := mul_nonsing_inv _ hA
    calc Y * A⁻¹ = (A⁻¹ * A) * (Y * A⁻¹) := by rw [l, one_mul]
      _ = A⁻¹ * (A * Y) * A⁻¹ := by simp only [mul_assoc]
      _ = A⁻¹ * Y * (A * A⁻¹) := by rw [← h.eq]; simp only [mul_assoc]
      _ = A⁻¹ * Y := by rw [r, mul_one]
  · rw [nonsing_inv_apply_not_isUnit _ hA]
    exact Commute.zero_right Y

lemma commute_intervalIntegral {G : ℝ → Matrix n n ℂ} {a b : ℝ}
    (hG : ContinuousOn G (Set.uIcc a b)) (hY : ∀ s : ℝ, Commute Y (G s)) :
    Commute Y (∫ s in a..b, G s) := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    ContinuousLinearMap.mul ℝ _ Y - (ContinuousLinearMap.mul ℝ _).flip Y
  have h : L (∫ s in a..b, G s) = ∫ s in a..b, L (G s) :=
    (L.intervalIntegral_comp_comm hG.intervalIntegrable).symm
  have zero : ∀ s, L (G s) = 0 := fun s ↦ sub_eq_zero.2 (hY s).eq
  simp only [zero, intervalIntegral.integral_zero] at h
  exact sub_eq_zero.1 h

lemma intervalIntegrable_trace_mul_inv_one_add_smul_mul (hX : ‖X‖ ≤ 2⁻¹) (D : Matrix n n ℂ) :
    IntervalIntegrable (fun s : ℝ ↦ (D * ((1 + s • X)⁻¹ * X)).trace) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  exact continuous_id.matrix_trace.comp_continuousOn
    (continuousOn_const.mul (continuousOn_inv_one_add_smul_mul hX))

lemma integral_trace_mul_inv_one_add_smul_mul (hX : ‖X‖ ≤ 2⁻¹) (D : Matrix n n ℂ) :
    ∫ s : ℝ in 0..1, (D * ((1 + s • X)⁻¹ * X)).trace = (D * logOneAdd X).trace := by
  let L : Matrix n n ℂ →L[ℂ] ℂ :=
    (traceLinearMap n ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ D).toContinuousLinearMap
  exact L.intervalIntegral_comp_comm (continuousOn_inv_one_add_smul_mul hX).intervalIntegrable

/-- Jacobi's formula along `t ↦ exp (t • M)`, by the group law. -/
lemma hasDerivAt_det_exp_smul (M : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp (t • M)).det)
      ((NormedSpace.exp (s • M)).det * M.trace) s := by
  have at_zero : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • M)) M 0 := by
    -- `using!`: the two instances of the topology on matrices agree only up to defeq.
    simpa using! hasDerivAt_exp_smul_const M (0 : ℝ)
  have jac := New.hasDerivAt_det_of_eq_one (by simp) at_zero
  have shifted : HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp ((t - s) • M)).det) M.trace s :=
    HasDerivAt.comp_sub_const s s (by rwa [sub_self])
  have law : ∀ t : ℝ, (NormedSpace.exp (s • M)).det * (NormedSpace.exp ((t - s) • M)).det
      = (NormedSpace.exp (t • M)).det := by
    intro t
    rw [← det_mul, ← Matrix.exp_add_of_commute _ _
      (((Commute.refl M).smul_left s).smul_right (t - s)), ← add_smul, add_sub_cancel]
  simpa only [law] using shifted.const_mul (NormedSpace.exp (s • M)).det

/-- `det (exp M) = det (exp (M/n))^n → exp (tr M)`. -/
lemma det_exp (M : Matrix n n ℂ) : (NormedSpace.exp M).det = cexp M.trace := by
  set f : ℝ → ℂ := fun t ↦ (NormedSpace.exp (t • M)).det with hf
  have f0 : f 0 = 1 := by simp [hf]
  have deriv : HasDerivAt f M.trace 0 := by
    have h := hasDerivAt_det_exp_smul M 0
    simpa [hf] using h
  have power : ∀ k : ℕ, k ≠ 0 → f ((k : ℝ)⁻¹) ^ k = (NormedSpace.exp M).det := by
    intro k hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [hf]
    change (NormedSpace.exp ((k : ℝ)⁻¹ • M)).det ^ k = _
    rw [← det_pow, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hk', one_smul]
  have step : Tendsto (fun k : ℕ ↦ (k : ℂ) * (f ((k : ℝ)⁻¹) - 1)) atTop (𝓝 M.trace) := by
    have small : Tendsto (fun k : ℕ ↦ ((k : ℝ))⁻¹) atTop (𝓝[>] 0) :=
      tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
    have h := deriv.tendsto_slope_zero_right.comp small
    refine h.congr fun k ↦ ?_
    simp [f0, Complex.real_smul]
  have limit := Complex.tendsto_one_add_pow_exp_of_tendsto step
  have const : Tendsto (fun k : ℕ ↦ (1 + (f ((k : ℝ)⁻¹) - 1)) ^ k) atTop
      (𝓝 (NormedSpace.exp M).det) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    rw [add_sub_cancel, power k hk]
  exact tendsto_nhds_unique const limit

lemma hasDerivWithinAt_exp_neg_of_commute {L : ℝ → Matrix n n ℂ} {L' : Matrix n n ℂ} {S : Set ℝ}
    {s : ℝ} (hL : HasDerivAt L L' s) (h_comm : ∀ t ∈ S, Commute (L s) (L t)) :
    HasDerivWithinAt (fun t : ℝ ↦ NormedSpace.exp (-L t)) (NormedSpace.exp (-L s) * -L') S s := by
  have origin : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
      (1 : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) (L s - L s) := by
    -- `using!`: the two instances of the topology on matrices agree only up to defeq.
    simpa using! hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ)
  have increment : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (L s - L t)) (-L') s :=
    origin.comp_hasDerivAt s (hL.const_sub (L s))
  have factor : ∀ t ∈ S,
      NormedSpace.exp (-L t) = NormedSpace.exp (-L s) * NormedSpace.exp (L s - L t) := by
    intro t ht
    have c : Commute (-L s) (L s - L t) :=
      ((Commute.refl (L s)).sub_right (h_comm t ht)).neg_left
    rw [← Matrix.exp_add_of_commute _ _ c]
    congr 1
    abel
  refine (increment.const_mul (NormedSpace.exp (-L s))).hasDerivWithinAt.congr factor ?_
  rw [sub_self, NormedSpace.exp_zero, mul_one]

lemma inv_one_add_smul_mul_mul_one_add_smul (hX : ‖X‖ ≤ 2⁻¹) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : (1 + s • X)⁻¹ * X * (1 + s • X) = X := by
  have c : Commute X (1 + s • X) :=
    (Commute.one_right X).add_right ((Commute.refl X).smul_right s)
  rw [Matrix.mul_assoc, c.eq, ← Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_one_add_smul_ne_zero hX hs)), Matrix.one_mul]

/-- `exp (-L t) (1 + tX)` is constant, where `L t = ∫₀ᵗ (1 + sX)⁻¹ X ds`. -/
lemma exp_logOneAdd (hX : ‖X‖ ≤ 2⁻¹) : NormedSpace.exp (logOneAdd X) = 1 + X := by
  set L : ℝ → Matrix n n ℂ := fun t ↦ ∫ s in 0..t, (1 + s • X)⁻¹ * X with hL
  have comm : ∀ Z : Matrix n n ℂ, Commute Z X → ∀ t ∈ Set.Icc (0 : ℝ) 1, Commute Z (L t) := by
    intro Z hZ t ht
    refine commute_intervalIntegral ((continuousOn_inv_one_add_smul_mul hX).mono
      (Set.uIcc_subset_uIcc_left ?_)) fun s ↦ (commute_inv_one_add_smul hZ s).mul_right hZ
    rwa [Set.uIcc_of_le zero_le_one]
  set F : ℝ → Matrix n n ℂ := fun t ↦ NormedSpace.exp (-L t) * (1 + t • X) with hF
  have deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F 0 (Set.Icc 0 1) s := by
    intro s hs
    have d1 := hasDerivWithinAt_exp_neg_of_commute (L := L) (S := Set.Icc 0 1)
      (hasDerivAt_integral_inv_one_add_smul_mul hX hs)
      fun t ht ↦ comm _ (comm X (Commute.refl X) s hs).symm t ht
    have d2 : HasDerivAt (fun t : ℝ ↦ 1 + t • X) X s := by
      -- `using!`: the two instances of the topology on matrices agree only up to defeq.
      simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const X).const_add (1 : Matrix n n ℂ)
    refine (d1.mul d2.hasDerivWithinAt).congr_deriv ?_
    rw [Matrix.mul_assoc, Matrix.neg_mul, inv_one_add_smul_mul_mul_one_add_smul hX hs,
      Matrix.mul_neg, Matrix.neg_mul, neg_add_cancel]
  have const : F 1 = F 0 := by
    refine constant_of_has_deriv_right_zero (fun s hs ↦ (deriv s hs).continuousWithinAt)
      (fun s hs ↦ ?_) 1 (Set.right_mem_Icc.2 zero_le_one)
    exact (deriv s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
  have F0 : F 0 = 1 := by simp [hF, hL]
  have F1 : F 1 = NormedSpace.exp (-logOneAdd X) * (1 + X) := by
    simp only [hF, one_smul]
    rfl
  rw [F0, F1] at const
  have inv : NormedSpace.exp (logOneAdd X) * NormedSpace.exp (-logOneAdd X) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (logOneAdd X)).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have h := congrArg (NormedSpace.exp (logOneAdd X) * ·) const
  simp only [← Matrix.mul_assoc, inv, Matrix.one_mul, Matrix.mul_one] at h
  exact h.symm

lemma det_one_add_eq_exp_trace_logOneAdd (hX : ‖X‖ ≤ 2⁻¹) :
    (1 + X).det = cexp (logOneAdd X).trace := by
  rw [← det_exp, exp_logOneAdd hX]

/-- The integrand reflects under `s ↦ 1 - s` when `1 + X` preserves the form `J`. -/
lemma conjTranspose_inv_one_add_smul_mul_form {X J : Matrix n n ℂ}
    (h_form : (1 + X)ᴴ * J * (1 + X) = J) (h_norm : ‖X‖ ≤ 2⁻¹) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((1 + s • X)⁻¹ * X)ᴴ * J = -(J * ((1 + (1 - s) • X)⁻¹ * X)) := by
  have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  set A : Matrix n n ℂ := 1 + s • X with hA
  set B : Matrix n n ℂ := 1 + (1 - s) • X with hB
  have Aunit : IsUnit A.det := isUnit_iff_ne_zero.2 (det_one_add_smul_ne_zero h_norm hs)
  have Bunit : IsUnit B.det := isUnit_iff_ne_zero.2 (det_one_add_smul_ne_zero h_norm hs')
  have polar : Xᴴ * J + J * X + Xᴴ * J * X = 0 := by
    rw [conjTranspose_add, conjTranspose_one] at h_form
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one] at h_form
    linear_combination (norm := noncomm_ring) h_form
  have Ah : Aᴴ = 1 + s • Xᴴ := by
    rw [hA, conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial]
  have key : Xᴴ * J * B = -(Aᴴ * (J * X)) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [Ah, hB, ← polar]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, sub_smul, one_smul]
    abel
  have comm : A⁻¹ * X = X * A⁻¹ := (commute_inv_one_add_smul (Commute.refl X) s).eq.symm
  have comm' : X * B⁻¹ = B⁻¹ * X := (commute_inv_one_add_smul (Commute.refl X) (1 - s)).eq
  have cancel : (A⁻¹)ᴴ * Aᴴ = 1 := by
    rw [← conjTranspose_mul, mul_nonsing_inv _ Aunit, conjTranspose_one]
  calc (A⁻¹ * X)ᴴ * J = (A⁻¹)ᴴ * (Xᴴ * J * B) * B⁻¹ := by
        rw [comm, conjTranspose_mul]
        simp only [Matrix.mul_assoc, mul_nonsing_inv _ Bunit, Matrix.mul_one]
    _ = -((A⁻¹)ᴴ * Aᴴ * (J * (X * B⁻¹))) := by
        rw [key]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(J * (B⁻¹ * X)) := by rw [cancel, Matrix.one_mul, comm']

/-- The logarithm of an isometry of `diag ε` near `1` is infinitesimally isometric. -/
lemma logOneAdd_mem_unitaryLie {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} (g : USign ε)
    (h_near : ‖((g : GL n ℂ) : Matrix n n ℂ) - 1‖ ≤ 2⁻¹) :
    logOneAdd (((g : GL n ℂ) : Matrix n n ℂ) - 1) ∈ unitaryLie (signMatrix ε) := by
  set X : Matrix n n ℂ := ((g : GL n ℂ) : Matrix n n ℂ) - 1 with hX
  set J : Matrix n n ℂ := signMatrix ε with hJ
  set G : ℝ → Matrix n n ℂ := fun s ↦ (1 + s • X)⁻¹ * X with hG
  have h_form : (1 + X)ᴴ * J * (1 + X) = J := by
    rw [hX, add_sub_cancel]
    exact g.property
  have reflect : ∀ s ∈ Set.uIcc (0 : ℝ) 1, (G s)ᴴ * J = -(J * G (1 - s)) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact conjTranspose_inv_one_add_smul_mul_form h_form h_near hs
  have int : IntervalIntegrable G MeasureTheory.volume 0 1 :=
    (continuousOn_inv_one_add_smul_mul h_near).intervalIntegrable
  let left : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (ContinuousLinearMap.mul ℝ _).flip J ∘L
    (starL' ℝ (A := Matrix n n ℂ)).toContinuousLinearMap
  have h_left : ∫ s in 0..1, (G s)ᴴ * J = (logOneAdd X)ᴴ * J :=
    left.intervalIntegral_comp_comm int
  have h_right : ∫ s in 0..1, J * G s = J * logOneAdd X :=
    (ContinuousLinearMap.mul ℝ _ J).intervalIntegral_comp_comm int
  have flip : ∫ s in 0..1, J * G (1 - s) = ∫ s in 0..1, J * G s := by
    rw [intervalIntegral.integral_comp_sub_left (fun s ↦ J * G s), sub_self, sub_zero]
  change (logOneAdd X)ᴴ * J + J * logOneAdd X = 0
  rw [← h_left, ← h_right, integral_congr reflect, intervalIntegral.integral_neg, flip,
    neg_add_cancel]

/-- Compare the exponential series termwise with that of `e^{‖X‖} - 1`. -/
lemma norm_exp_sub_one_le (hX : ‖X‖ ≤ 1) : ‖NormedSpace.exp X - 1‖ ≤ 2 * ‖X‖ := by
  have tail : ∀ {𝔸 : Type _} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (a : 𝔸),
      HasSum (fun i : ℕ ↦ ((i + 1).factorial : ℝ)⁻¹ • a ^ (i + 1)) (NormedSpace.exp a - 1) := by
    intro 𝔸 _ _ _ a
    -- `using!`: the two instances of the topology agree only up to defeq.
    simpa using! (hasSum_nat_add_iff' 1).2 (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a)
  have scalar : HasSum (fun i : ℕ ↦ ((i + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (i + 1))
      (Real.exp ‖X‖ - 1) := by
    have h := tail ‖X‖
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa using h
  have le : ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
    refine (tail X).norm_le_of_bounded scalar fun i ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' X i.succ_pos) (by positivity)
  have h := Real.abs_exp_sub_one_le (x := ‖X‖) (by rwa [abs_norm])
  rw [abs_norm] at h
  exact le.trans ((le_abs_self _).trans h)

lemma norm_logOneAdd_le (hX : ‖X‖ ≤ 2⁻¹) : ‖logOneAdd X‖ ≤ 2 * ‖X‖ := by
  have bound : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖(1 + s • X)⁻¹ * X‖ ≤ 2 * ‖X‖ := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
    refine norm_le_two_mul_of_fixed (T := s • X) ?_ (norm_smul_le_of_le_one s hX hs')
    have h : (1 + s • X) * ((1 + s • X)⁻¹ * X) = X := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv _
        (isUnit_iff_ne_zero.2 (det_one_add_smul_ne_zero hX hs')), Matrix.one_mul]
    rwa [Matrix.add_mul, Matrix.one_mul] at h
  have h := intervalIntegral.norm_integral_le_of_norm_le_const bound
  simpa [logOneAdd] using h

/-- Pythagoras for an orthogonal projection of the columns. -/
lemma norm_proj_mul_le (hP : IsStarProjection P) (hX : ‖X‖ ≤ ρ) : ‖P * X‖ ≤ ρ := by
  have idem : P * P = P := hP.isIdempotentElem
  have self : Pᴴ = P := hP.isSelfAdjoint
  have para : (P * X)ᴴ * (P * X) = Xᴴ * (P * X) := by
    rw [conjTranspose_mul, self, Matrix.mul_assoc, ← Matrix.mul_assoc P, idem]
  have perp : (X - P * X)ᴴ * (X - P * X) = Xᴴ * X - Xᴴ * (P * X) := by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, para]
    have h : (P * X)ᴴ * X = Xᴴ * (P * X) := by
      rw [conjTranspose_mul, self, Matrix.mul_assoc]
    rw [h, sub_self, sub_zero]
  have pyth : ‖X - P * X‖ ^ 2 = ‖X‖ ^ 2 - ‖P * X‖ ^ 2 := by
    have h := congrArg Matrix.trace perp
    rw [← para, trace_sub, trace_star_mul_self_eq_norm_sq, trace_star_mul_self_eq_norm_sq,
      trace_star_mul_self_eq_norm_sq] at h
    exact_mod_cast h
  refine (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg X) ?_).trans hX
  have := sq_nonneg ‖X - P * X‖
  linarith

/-- The diagonal matrix whose entry at `i` is `1` if `p i` holds and `0` otherwise. -/
def coordProj (p : n → Prop) [DecidablePred p] : Matrix n n ℂ :=
  diagonal fun i : n ↦ if p i then 1 else 0

lemma isStarProjection_coordProj (p : n → Prop) [DecidablePred p] :
    IsStarProjection (coordProj p) := by
  refine ⟨?_, ?_⟩
  · change coordProj p * coordProj p = coordProj p
    rw [coordProj, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i ↦ by split_ifs <;> simp)
  · change (coordProj p)ᴴ = coordProj p
    rw [coordProj, diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i ↦ by rw [Pi.star_apply]; split_ifs <;> simp)

/-- Deleting entries shortens the vector of entries. -/
lemma norm_entryMask_le {n : Type} [Fintype n] {X : Matrix n n ℂ} {r : n → n → Prop}
    [DecidableRel r] : ‖entryMask r X‖ ≤ ‖X‖ := by
  classical
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  have e : entryMask r X i j = if r i j then X i j else 0 := rfl
  rw [e]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- `Re v* X v ≥ |v|² (1 - ‖X - 1‖)`, so `X + X*` is positive definite. -/
lemma posDef_add_conjTranspose_of_norm_sub_one_lt (h_near : ‖X - 1‖ < 1) : (X + Xᴴ).PosDef := by
  have herm : (X + Xᴴ).IsHermitian := isHermitian_add_transpose_self X
  refine PosDef.of_dotProduct_mulVec_pos herm fun v hv ↦
    Complex.pos_iff.2 ⟨?_, (herm.im_star_dotProduct_mulVec_self v).symm⟩
  set E : Matrix n n ℂ := X - 1 with hE
  set m : ℝ := ∑ i, ‖v i‖ ^ 2 with hm
  have len : star v ⬝ᵥ v = (m : ℂ) := by
    rw [hm]
    push_cast
    exact sum_congr rfl fun i _ ↦ Complex.conj_mul' _
  have mpos : 0 < m := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩
  have outer : ‖vecMulVec v (star v)‖ = m := by
    refine (sq_eq_sq₀ (norm_nonneg _) mpos.le).1 ?_
    rw [frobenius_norm_sq_eq_sum, hm, sq (∑ i, ‖v i‖ ^ 2), sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [vecMulVec_apply, Pi.star_apply, norm_mul, norm_star, mul_pow]
  have tr : (E * vecMulVec v (star v)).trace = star v ⬝ᵥ E *ᵥ v := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      mul_sum]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have small : ‖star v ⬝ᵥ E *ᵥ v‖ ≤ ‖E‖ * m := by
    rw [← tr, ← outer]
    exact norm_trace_mul_le_norm_mul_norm _ _
  have lower : -(‖E‖ * m) ≤ (star v ⬝ᵥ E *ᵥ v).re :=
    (abs_le.1 ((Complex.abs_re_le_norm _).trans small)).1
  have split : (star v ⬝ᵥ X *ᵥ v).re = m + (star v ⬝ᵥ E *ᵥ v).re := by
    have e : X = 1 + E := by rw [hE, add_sub_cancel]
    conv_lhs => rw [e]
    rw [add_mulVec, one_mulVec, dotProduct_add, len, Complex.add_re, Complex.ofReal_re]
  have conj : star v ⬝ᵥ Xᴴ *ᵥ v = star (star v ⬝ᵥ X *ᵥ v) := by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  rw [add_mulVec, dotProduct_add, Complex.add_re, conj, Complex.star_def, Complex.conj_re, split]
  have : ‖E‖ * m < m := mul_lt_of_lt_one_left mpos h_near
  linarith

lemma pos_of_mem_spectrum_add_star (h_near : ‖X - 1‖ < 1) {x : ℝ}
    (hx : x ∈ spectrum ℝ (X + star X)) : 0 < x := by
  have h := posDef_add_conjTranspose_of_norm_sub_one_lt h_near
  rw [star_eq_conjTranspose, h.1.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact h.eigenvalues_pos i

lemma isAccretive_of_norm_sub_one_lt (h_near : ‖X - 1‖ < 1) : X.IsAccretive :=
  posDef_add_conjTranspose_of_norm_sub_one_lt h_near

end New.DiscreteSeries

end FrobeniusNormTools

end
