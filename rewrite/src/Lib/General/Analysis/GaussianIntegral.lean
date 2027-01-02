import Lib.Base

/-!
# Matrix length estimates and the complex Gaussian integral

Model: `ℂⁿ` with the usual length.  Operator norms are bounded coordinate by coordinate; a matrix
which lengthens every vector has `|det| ≥ 1`; an accretive quadratic form is diagonalised by a
change of frame and the Gaussian integral is then a product of one-variable integrals.
-/

/-! ## Operator norm, entries, and Ostrowski–Taussky -/

namespace New

open Matrix Norms.L2Operator ComplexOrder Fintype

variable {m n : Type _} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m n ℂ}

/-- An entry is one coordinate of the image of a unit vector. -/
lemma norm_apply_le_l2_opNorm (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ := by
  let y : EuclideanSpace ℂ m := WithLp.toLp 2 (A *ᵥ Pi.single j 1)
  have h1 : ‖y i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
  have h2 : ‖y‖ ≤ ‖A‖ * ‖EuclideanSpace.single j (1 : ℂ)‖ :=
    A.l2_opNorm_mulVec (EuclideanSpace.single j 1)
  simpa [y] using h1.trans h2

/-- Entrywise bound `M` gives operator norm at most `|m| |n| M`. -/
lemma l2_opNorm_le_of_apply {M : ℝ} (h_apply : ∀ (i : m) (j : n), ‖A i j‖ ≤ M) :
    ‖A‖ ≤ card m * card n * M := by
  have h0 : (0 : ℝ) ≤ card m * card n * M := by
    rcases isEmpty_or_nonempty m with hm | ⟨⟨i⟩⟩
    · simp
    rcases isEmpty_or_nonempty n with hn | ⟨⟨j⟩⟩
    · simp
    have : 0 ≤ M := (norm_nonneg _).trans (h_apply i j)
    positivity
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun x ↦ ?_
  let y : EuclideanSpace ℂ m := WithLp.toLp 2 (A *ᵥ (WithLp.ofLp x))
  change ‖y‖ ≤ _
  have hsum : ‖y‖ ≤ ∑ i, ‖y i‖ := by
    have h1 : ‖y‖ ^ 2 ≤ (∑ i, ‖y i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1
  have hrow : ∀ i, ‖y i‖ ≤ card n * (M * ‖x‖) := by
    intro i
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (M * ‖x‖) fun j _ ↦ ?_).trans_eq (by simp)
    rw [norm_mul]
    exact mul_le_mul (h_apply i j) (PiLp.norm_apply_le x j) (norm_nonneg _)
      ((norm_nonneg _).trans (h_apply i j))
  refine hsum.trans ((Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq ?_)
  simp [mul_assoc]

lemma l2_opNorm_single [DecidableEq m] {i : m} {j : n} {c : ℂ} : ‖single i j c‖ = ‖c‖ := by
  refine le_antisymm ?_ (by simpa using norm_apply_le_l2_opNorm (A := single i j c) i j)
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have h : (WithLp.toLp 2 (single i j c *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ m)
      = EuclideanSpace.single i (c * x j) := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [single_mulVec]
    · simp [single_mulVec, hk]
  change ‖(WithLp.toLp 2 (single i j c *ᵥ WithLp.ofLp x) : EuclideanSpace ℂ m)‖ ≤ _
  rw [h, PiLp.norm_single, norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j) (norm_nonneg _)

/-- A matrix that lengthens no vector less than `1` has volume factor at least `1`. -/
lemma one_le_norm_det_of_expanding {M : Matrix n n ℂ}
    (h : ∀ x : n → ℂ, (star x ⬝ᵥ x).re ≤ (star (M *ᵥ x) ⬝ᵥ (M *ᵥ x)).re) : 1 ≤ ‖M.det‖ := by
  have hH : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  have heig : ∀ i, 1 ≤ hH.eigenvalues i := by
    intro i
    let e : n → ℂ := WithLp.ofLp (hH.eigenvectorBasis i)
    have he : (star e ⬝ᵥ e).re = 1 := by
      have h1 : inner ℂ (hH.eigenvectorBasis i) (hH.eigenvectorBasis i) = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 i]
        simp
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      exact congrArg Complex.re h1
    have hMe : star (M *ᵥ e) ⬝ᵥ (M *ᵥ e) = star e ⬝ᵥ ((Mᴴ * M) *ᵥ e) := by
      rw [← mulVec_mulVec, star_mulVec, dotProduct_mulVec]
      simp only [dotProduct_mulVec]
    have h2 := h e
    rw [hMe, hH.mulVec_eigenvectorBasis, dotProduct_smul, Complex.smul_re, he] at h2
    simpa using h2
  have hdet : (Mᴴ * M).det = ((∏ i, hH.eigenvalues i : ℝ) : ℂ) := by
    rw [hH.det_eq_prod_eigenvalues]
    push_cast
    rfl
  have h1 : 1 ≤ ∏ i, hH.eigenvalues i := by
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : n ↦ (1 : ℝ))
      (fun _ _ ↦ zero_le_one) fun i _ ↦ heig i
  have h2 : ‖M.det‖ ^ 2 = ∏ i, hH.eigenvalues i := by
    have h3 : ((‖M.det‖ ^ 2 : ℝ) : ℂ) = ((∏ i, hH.eigenvalues i : ℝ) : ℂ) := by
      rw [← hdet, det_mul, det_conjTranspose, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    exact_mod_cast h3
  nlinarith [norm_nonneg M.det]

/-- **Ostrowski–Taussky**: `0 ≤ H ≤ Θ + Θᴴ` implies `|det H| ≤ 2ⁿ |det Θ|`. -/
lemma ostrowski_taussky {Θ H : Matrix n n ℂ} (hH : H.PosSemidef)
    (h_sub : (Θ + Θᴴ - H).PosSemidef) : ‖H.det‖ ≤ 2 ^ card n * ‖Θ.det‖ := by
  by_cases h_det : H.det = 0
  · simp [h_det]
  have hpd : H.PosDef := hH.posDef_iff_det_ne_zero.2 h_det
  -- in the frame where `H` is the identity, `2Θ` does not shorten vectors
  obtain ⟨B, hBu, hB⟩ : ∃ B : Matrix n n ℂ, IsUnit B ∧ H = Bᴴ * B := by
    open scoped MatrixOrder in
    obtain ⟨B, hBu, hB⟩ :=
      CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hpd.isStrictlyPositive
    exact ⟨B, hBu, hB⟩
  have hBd : IsUnit B.det := (isUnit_iff_isUnit_det _).1 hBu
  set C := B⁻¹ with hC
  have hBC : B * C = 1 := mul_nonsing_inv _ hBd
  set M := Cᴴ * ((2 : ℂ) • Θ) * C with hM
  have h_exp : ∀ x : n → ℂ, (star x ⬝ᵥ x).re ≤ (star (M *ᵥ x) ⬝ᵥ (M *ᵥ x)).re := by
    intro x
    set y := C *ᵥ x with hy
    have hHy : star y ⬝ᵥ (H *ᵥ y) = star x ⬝ᵥ x := by
      have h1 : B *ᵥ y = x := by rw [hy, mulVec_mulVec, hBC, one_mulVec]
      rw [hB, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, h1]
    have hxMx : star x ⬝ᵥ (M *ᵥ x) = 2 * (star y ⬝ᵥ (Θ *ᵥ y)) := by
      rw [hM, ← mulVec_mulVec, ← mulVec_mulVec, ← hy, dotProduct_mulVec, ← star_mulVec, ← hy,
        smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h2 := h_sub.re_dotProduct_nonneg y
    have h3 : (star y ⬝ᵥ (Θᴴ *ᵥ y)).re = (star y ⬝ᵥ (Θ *ᵥ y)).re := by
      have : star y ⬝ᵥ (Θᴴ *ᵥ y) = star (star y ⬝ᵥ (Θ *ᵥ y)) := by
        symm
        rw [star_dotProduct, star_mulVec, star_star, ← dotProduct_mulVec]
      rw [this, Complex.star_def, Complex.conj_re]
    rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, hHy] at h2
    have h4 : (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ (M *ᵥ x)).re := by
      rw [hxMx]
      simp only [RCLike.re_to_complex, Complex.sub_re, Complex.add_re, h3] at h2
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    -- Cauchy–Schwarz: `|x|² ≤ Re⟨x, Mx⟩ ≤ |x| |Mx|`
    have hn : ∀ z : n → ℂ, (star z ⬝ᵥ z).re = ‖(WithLp.toLp 2 z : EuclideanSpace ℂ n)‖ ^ 2 := by
      intro z
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
      rfl
    have hcs : (star x ⬝ᵥ (M *ᵥ x)).re ≤
        ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ *
          ‖(WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ n)‖ := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [hn, hn]
    rw [hn] at h4
    have := h4.trans hcs
    nlinarith [norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℂ n),
      norm_nonneg (WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℂ n)]
  have h1 := one_le_norm_det_of_expanding h_exp
  have h2 : ‖M.det‖ * ‖H.det‖ = 2 ^ card n * ‖Θ.det‖ := by
    have hdet1 : B.det * C.det = 1 := by rw [← det_mul, hBC, det_one]
    have hnorm : ‖B.det‖ * ‖C.det‖ = 1 := by rw [← norm_mul, hdet1, norm_one]
    rw [hM, hB, det_mul, det_mul, det_mul, det_smul, det_conjTranspose, det_conjTranspose]
    simp only [norm_mul, norm_star, norm_pow, RCLike.norm_ofNat]
    linear_combination (2 ^ card n * ‖Θ.det‖ * (‖B.det‖ * ‖C.det‖ + 1)) * hnorm
  calc ‖H.det‖ = 1 * ‖H.det‖ := (one_mul _).symm
    _ ≤ ‖M.det‖ * ‖H.det‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := h2

end New

/-! ## Accretive matrices and the Gaussian integral on `ℂⁿ` -/

section GaussianIntegral

open MeasureTheory Matrix Complex Finset ComplexOrder MatrixOrder PiLp CStarAlgebra NNReal WithLp

variable {ι : Type _} [Fintype ι] (x : ι → ℂ) {A : Matrix ι ι ℂ}

/-- The quadratic form of `A` has positive real part. -/
def Matrix.IsAccretive (A : Matrix ι ι ℂ) : Prop := (A + Aᴴ).PosDef

omit [Fintype ι] in
lemma Matrix.PosDef.isAccretive (hA : A.PosDef) : A.IsAccretive := hA.add hA.conjTranspose

lemma Matrix.IsAccretive.det_ne_zero [DecidableEq ι]
    (hA : A.IsAccretive) : A.det ≠ 0 := by
  intro h_det
  obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.2 h_det
  have h1 := hA.dotProduct_mulVec_pos hv
  have h2 : star v ⬝ᵥ (Aᴴ *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← star_mulVec, hAv, star_zero, zero_dotProduct]
  rw [add_mulVec, dotProduct_add, hAv, dotProduct_zero, h2, add_zero] at h1
  exact lt_irrefl _ h1

namespace New.Fock

/-- Lebesgue measure on `ℂⁿ` normalised so that `exp (-|x|²)` has mass `1`. -/
noncomputable def normalizedVolume (ι : Type*) [Fintype ι] : Measure (ι → ℂ) :=
  NNReal.pi⁻¹ ^ Fintype.card ι • volume

instance : (normalizedVolume ι).IsAddHaarMeasure := .nnreal_smul _ (by simp [pi_ne_zero])

/-- A complex linear change of variables scales volume by `|det|²`. -/
lemma map_mulVec_addHaar_eq_smul [DecidableEq ι]
    {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {u : Matrix ι ι ℂ} (hu : det u ≠ 0) :
    μ.map (fun x : ι → ℂ ↦ u *ᵥ x) = (ENNReal.ofReal (‖u.det‖ ^ 2))⁻¹ • μ := by
  let f : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) := u.toLin'.restrictScalars ℝ
  have h_det : LinearMap.det f = ‖u.det‖ ^ 2 := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq]
  have h_pos : 0 < ‖u.det‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  change μ.map f = _
  rw [μ.map_linearMap_addHaar_eq_smul_addHaar (h_det.trans_ne h_pos.ne'), h_det,
    abs_of_pos (inv_pos.2 h_pos), ENNReal.ofReal_inv_of_pos h_pos]

lemma _root_.New.lintegral_eq_norm_det_sq_mul_lintegral_mulVec [DecidableEq ι]
    (u : Matrix ι ι ℂ) (hu : u.det ≠ 0) (g : (ι → ℂ) → ENNReal) :
    ∫⁻ y : ι → ℂ, g y = ENNReal.ofReal (‖u.det‖ ^ 2) * ∫⁻ y : ι → ℂ, g (u *ᵥ y) := by
  have h_emb : MeasurableEmbedding (fun y : ι → ℂ ↦ u *ᵥ y) :=
    Continuous.measurableEmbedding (by fun_prop) (mulVec_injective_of_det_ne_zero hu)
  have h_pos : 0 < ‖u.det‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  rw [← h_emb.lintegral_map, map_mulVec_addHaar_eq_smul hu, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by simpa using h_pos.ne') ENNReal.ofReal_ne_top, one_mul]

lemma star_dotProduct_self_eq_sum : star x ⬝ᵥ x = (∑ i : ι, ‖x i‖ ^ 2 : ℝ) := by
  push_cast
  exact sum_congr rfl fun i _ ↦ Complex.conj_mul' (x i)

lemma star_dotProduct_self_eq_norm_sq : star x ⬝ᵥ x = (‖toLp 2 x‖ : ℂ) ^ 2 := by
  rw [star_dotProduct_self_eq_sum, EuclideanSpace.norm_eq, ← ofReal_pow,
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]

lemma norm_sq_le_re_star_dotProduct_self : ‖x‖ ^ 2 ≤ (star x ⬝ᵥ x).re := by
  have h : ‖x‖ ≤ ‖toLp 2 x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ PiLp.norm_apply_le (toLp 2 x) i
  rw [star_dotProduct_self_eq_norm_sq, ← ofReal_pow, ofReal_re]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **Simultaneous diagonalisation**: in a suitable frame an accretive form is diagonal with
`Re dᵢ > 0`. -/
lemma exists_eq_conjTranspose_mul_diagonal_mul [DecidableEq ι] (hA : A.IsAccretive) :
    ∃ (p : GL ι ℂ) (d : ι → ℂ),
      A = (p : Matrix ι ι ℂ)ᴴ * diagonal d * (p : Matrix ι ι ℂ) ∧ ∀ i : ι, 0 < (d i).re := by
  -- `A = H + iK` with `H, K` Hermitian and `H > 0`
  set H : Matrix ι ι ℂ := (2⁻¹ : ℂ) • (A + Aᴴ) with hHdef
  set K : Matrix ι ι ℂ := (-I / 2) • (A - Aᴴ) with hKdef
  have hHpd : H.PosDef := hA.smul (by norm_num [Complex.lt_def])
  have hK : K.IsHermitian := by
    change Kᴴ = K
    rw [hKdef, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
    have : star (-I / 2) = I / 2 := by simp [star_div₀]
    rw [this]
    module
  have hdecomp : A = H + I • K := by
    have h1 : I * (-I / 2) = 2⁻¹ := by
      rw [mul_div_assoc', mul_neg, I_mul_I, neg_neg, one_div]
    rw [hHdef, hKdef, smul_smul, h1]
    module
  obtain ⟨b, hbu, hb⟩ := isStrictlyPositive_iff_eq_star_mul_self.1 hHpd.isStrictlyPositive
  lift b to GL ι ℂ using hbu with B
  -- diagonalise `K` in the frame where `H = 1`
  set C : Matrix ι ι ℂ := (B : Matrix ι ι ℂ)⁻¹ with hC
  have hBd : IsUnit (B : Matrix ι ι ℂ).det := (isUnit_iff_isUnit_det _).1 B.isUnit
  have hBC : (B : Matrix ι ι ℂ) * C = 1 := mul_nonsing_inv _ hBd
  have hCB : C * (B : Matrix ι ι ℂ) = 1 := nonsing_inv_mul _ hBd
  have hL : (Cᴴ * K * C).IsHermitian := isHermitian_conjTranspose_mul_mul C hK
  set U : Matrix ι ι ℂ := ↑hL.eigenvectorUnitary with hU
  have hUU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hL.eigenvectorUnitary.2
  have hUU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hUU
  have hspec : U * diagonal (ofReal ∘ hL.eigenvalues) * Uᴴ = Cᴴ * K * C := by
    rw [← star_eq_conjTranspose U]
    simpa [hU] using hL.spectral_theorem.symm
  let d : ι → ℂ := fun i ↦ 1 + I * hL.eigenvalues i
  have hd : diagonal d = 1 + I • diagonal (ofReal ∘ hL.eigenvalues) := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_add]
    rfl
  have hP : IsUnit (Uᴴ * (B : Matrix ι ι ℂ)) :=
    IsUnit.mul (IsUnit.of_mul_eq_one _ hUU') B.isUnit
  refine ⟨hP.unit, d, ?_, fun i ↦ by simp [d]⟩
  have hmid : U * diagonal d * Uᴴ = 1 + I • (Cᴴ * K * C) := by
    rw [hd, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, hUU, Matrix.mul_smul,
      Matrix.smul_mul, hspec]
  have hfin : (B : Matrix ι ι ℂ)ᴴ * (Cᴴ * K * C) * (B : Matrix ι ι ℂ) = K := by
    have h1 : (B : Matrix ι ι ℂ)ᴴ * Cᴴ = 1 := by
      rw [← conjTranspose_mul, hCB, conjTranspose_one]
    calc _ = ((B : Matrix ι ι ℂ)ᴴ * Cᴴ) * K * (C * (B : Matrix ι ι ℂ)) := by
          simp only [Matrix.mul_assoc]
      _ = K := by rw [h1, hCB, Matrix.one_mul, Matrix.mul_one]
  rw [IsUnit.unit_spec, conjTranspose_mul, conjTranspose_conjTranspose]
  calc A = (B : Matrix ι ι ℂ)ᴴ * (1 + I • (Cᴴ * K * C)) * (B : Matrix ι ι ℂ) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
          hfin, ← star_eq_conjTranspose, ← hb]
        exact hdecomp
    _ = _ := by
        rw [← hmid]
        simp only [Matrix.mul_assoc]

/-- One variable: split into real and imaginary parts and complete the square twice. -/
lemma integral_cexp_neg_star_mul {d : ℂ} (hd : 0 < d.re) (a : ℂ) :
    ∫ z : ℂ, exp (-(star z * (d * (z - a)))) = Real.pi / d := by
  have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd
  have hneg : (-d).re < 0 := by simpa using hd
  let f : ℝ → ℂ := fun s ↦ exp (-d * (s : ℂ) ^ 2 + d * a * s + 0)
  let g : ℝ → ℂ := fun t ↦ exp (-d * (t : ℂ) ^ 2 + -(I * d * a) * t + 0)
  have hfg : ∀ z : ℂ, exp (-(star z * (d * (z - a)))) = f z.re * g z.im := by
    intro z
    have hz : star z = (z.re : ℂ) - z.im * I := by apply Complex.ext <;> simp
    simp only [f, g, ← exp_add]
    congr 1
    rw [hz]
    linear_combination (-((z.re : ℂ) - z.im * I) * d) * (re_add_im z).symm
      + (d * (z.im : ℂ) ^ 2) * I_sq
  have hprod : ∫ z : ℂ, f z.re * g z.im = (∫ s, f s) * ∫ t, g t := by
    rw [← integral_prod_mul, ← Measure.volume_eq_prod]
    exact Complex.volume_preserving_equiv_real_prod.integral_comp'
      (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
  rw [integral_congr_ae (.of_forall hfg), hprod]
  simp only [f, g]
  rw [integral_cexp_quadratic hneg, integral_cexp_quadratic hneg, neg_neg]
  have hexp : exp (0 - (d * a) ^ 2 / (4 * -d)) * exp (0 - (-(I * d * a)) ^ 2 / (4 * -d)) = 1 := by
    rw [← exp_add, ← exp_zero]
    congr 1
    field_simp
    linear_combination (d * a ^ 2) * I_sq
  have hsqrt : ((Real.pi : ℂ) / d) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / d) ^ (1 / 2 : ℂ)
      = Real.pi / d := by
    rw [← cpow_add _ _ (div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hd0), add_halves,
      cpow_one]
  rw [mul_mul_mul_comm, hexp, mul_one, hsqrt]

/-- **Complex Gaussian integral**: `∫ exp(-x* A (x-a)) = (det A)⁻¹`. -/
lemma integral_gauss [DecidableEq ι] (hA : A.IsAccretive) (a : ι → ℂ) :
    ∫ x : ι → ℂ, exp (-(star x ⬝ᵥ A *ᵥ (x - a))) ∂normalizedVolume ι = A.det⁻¹ := by
  obtain ⟨p, d, rfl, hd⟩ := exists_eq_conjTranspose_mul_diagonal_mul hA
  set P : Matrix ι ι ℂ := (p : Matrix ι ι ℂ)
  let g (i : ι) (z : ℂ) : ℂ := exp (-(star z * (d i * (z - (P *ᵥ a) i))))
  -- in the coordinates `y = P x` the form is a sum of one-variable forms
  have h_form (x : ι → ℂ) :
      exp (-(star x ⬝ᵥ (Pᴴ * diagonal d * P) *ᵥ (x - a))) = ∏ i : ι, g i ((P *ᵥ x) i) := by
    have h1 : star x ⬝ᵥ (Pᴴ * diagonal d * P) *ᵥ (x - a)
        = star (P *ᵥ x) ⬝ᵥ (diagonal d *ᵥ (P *ᵥ x - P *ᵥ a)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_mulVec, ← star_mulVec]
    rw [h1, dotProduct, ← sum_neg_distrib, exp_sum]
    exact prod_congr rfl fun i _ ↦ by simp [g, mulVec_diagonal]
  have h_prod : ∫ y : ι → ℂ, ∏ i : ι, g i (y i) = ∏ i : ι, Real.pi / d i := by
    rw [integral_fintype_prod_volume_eq_prod g]
    exact prod_congr rfl fun i _ ↦ integral_cexp_neg_star_mul (hd i) _
  have h_det : (Pᴴ * diagonal d * P).det = ‖P.det‖ ^ 2 * ∏ i : ι, d i := by
    rw [det_mul, det_mul, det_conjTranspose, det_diagonal, ← Complex.conj_mul', Complex.star_def]
    ring
  have hP : P.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 p.isUnit).ne_zero
  have hmap : ∫ x : ι → ℂ, ∏ i : ι, g i ((P *ᵥ x) i)
      = (‖P.det‖ ^ 2)⁻¹ * ∏ i : ι, (Real.pi / d i) := by
    have h1 : ∫ y : ι → ℂ, ∏ i : ι, g i (y i) ∂(volume.map fun x : ι → ℂ ↦ P *ᵥ x)
        = ∫ x : ι → ℂ, ∏ i : ι, g i ((P *ᵥ x) i) :=
      integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))
    rw [← h1, map_mulVec_addHaar_eq_smul hP, integral_smul_measure, h_prod, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
  rw [integral_congr_ae (.of_forall h_form), normalizedVolume, integral_smul_nnreal_measure, hmap,
    h_det]
  rw [NNReal.smul_def, Complex.real_smul]
  push_cast
  rw [prod_div_distrib, prod_const, Finset.card_univ, NNReal.coe_real_pi, inv_pow, mul_inv]
  have hpi : (Real.pi : ℂ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (ofReal_ne_zero.2 Real.pi_ne_zero)
  field_simp

end New.Fock

end GaussianIntegral
