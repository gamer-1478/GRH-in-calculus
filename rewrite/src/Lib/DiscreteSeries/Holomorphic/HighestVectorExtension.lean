import Lib.General.Analysis.MeanValueAndTaylor
import Lib.General.LinearAlgebra.PolarDecomposition

/-!
# Exponentials in U(diag ε), extension past the triangular group, weighted circle means

Model: `U(diag ε)` is the set of frames with Gram matrix `diag ε` for the form `∑ εᵢ|xᵢ|²`; its
compact part is block diagonal unitary. Logarithms are taken eigenvalue by eigenvalue in an
orthonormal eigenbasis of a Cayley transform. A function on tuples in the group is holomorphic of
weight `u` if it extends to an analytic function of matrix entries which scales by `∏ bᵢᵢ^{uᵢ}`
under triangular column operations. Its mean over a torus circle is read off by Cauchy's formula,
and Fubini turns this into the reproducing integral over the compact group.
-/

/-! ## Exponentials -/

section ExpSurjective

open Matrix Complex Polynomial Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- `(1 + ih) / (1 - ih)` is the point of the unit circle with angle `2 arctan h`. -/
private lemma New.cayley_eq_exp_arctan (h : ℝ) :
    (1 + I * h) / (1 - I * h) = cexp ((2 * Real.arctan h : ℝ) * I) := by
  have hr : (0 : ℝ) < √(1 + h ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hrC : ((√(1 + h ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have plus : cexp ((Real.arctan h : ℝ) * I) = (1 + I * h) / (√(1 + h ^ 2) : ℝ) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    push_cast
    ring
  have minus : cexp (-((Real.arctan h : ℝ) * I)) = (1 - I * h) / (√(1 + h ^ 2) : ℝ) := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    push_cast
    ring
  have double : ((2 * Real.arctan h : ℝ) : ℂ) * I
      = (Real.arctan h : ℝ) * I - -((Real.arctan h : ℝ) * I) := by
    push_cast
    ring
  rw [double, Complex.exp_sub, plus, minus, div_div_div_cancel_right₀ hrC]

/-- Every `k` in `K = U(diag ε) ∩ U(n)` is `exp X` with `X` in the Lie algebra of `U(diag ε)` and
block diagonal. -/
theorem New.exists_expU_eq_maxCompactU (k : maxCompactU ε) :
    ∃ X : unitaryLie (signMatrix ε),
      expU X = (k : USign ε) ∧ (X : Matrix n n ℂ) ∈ blockDiagAlg ε := by
  set A : Matrix n n ℂ := ((k : USign ε) : Matrix n n ℂ) with hA
  have A_mem : A ∈ blockDiagAlg ε := mem_maxCompactU.1 k.property
  have AA : Aᴴ * A = 1 := by
    have h : Aᴴ * 1 * A = 1 := mem_U.1 k.property
    rwa [Matrix.mul_one] at h
  -- a point `z` of the unit circle which is not an eigenvalue
  have circle_infinite : (Metric.sphere (0 : ℂ) 1).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun t : ℝ ↦ (1 + I * t) / (1 - I * t)) (fun s t hst ↦ ?_) fun t ↦ ?_
    · simp only [New.cayley_eq_exp_arctan] at hst
      have den (t : ℝ) : (1 : ℂ) - I * t ≠ 0 := fun h ↦ by simpa using congrArg re h
      have h : (1 + I * s) / (1 - I * s) = (1 + I * t) / (1 - I * t) := by
        rw [New.cayley_eq_exp_arctan, New.cayley_eq_exp_arctan, hst]
      rw [div_eq_div_iff (den s) (den t)] at h
      have h2 : (s : ℂ) = t := by
        refine mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) ?_
        linear_combination h
      exact_mod_cast h2
    · simp only [mem_sphere_zero_iff_norm, New.cayley_eq_exp_arctan, norm_exp_ofReal_mul_I]
  obtain ⟨z, z_circle, z_spec⟩ := (circle_infinite.diff A.finite_spectrum).nonempty
  have z_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 z_circle
  have z_conj : z * star z = 1 := by
    rw [Complex.star_def, mul_conj, normSq_eq_norm_sq, z_norm]
    simp
  set u : Matrix n n ℂ := -(star z) • A with hu
  have uu : uᴴ * u = 1 := by
    rw [hu, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, AA, smul_smul, star_neg,
      star_star, neg_mul_neg, z_conj, one_smul]
  set M : Matrix n n ℂ := 1 + u with hM
  have M_unit : IsUnit M := by
    have h1 : IsUnit (algebraMap ℂ (Matrix n n ℂ) z - A) := spectrum.notMem_iff.1 z_spec
    have e : M = algebraMap ℂ (Matrix n n ℂ) (star z) * (algebraMap ℂ (Matrix n n ℂ) z - A) := by
      rw [mul_sub, ← map_mul, mul_comm (star z), z_conj, map_one, ← Algebra.smul_def, hM, hu,
        neg_smul, sub_eq_add_neg]
    have sz : star z ≠ 0 := right_ne_zero_of_mul_eq_one z_conj
    rw [e]
    exact ((isUnit_iff_ne_zero.2 sz).map (algebraMap ℂ (Matrix n n ℂ))).mul h1
  have M_det : IsUnit M.det := (isUnit_iff_isUnit_det M).1 M_unit
  -- the Cayley transform `H = i (1 - u)(1 + u)⁻¹` is hermitian
  set H : Matrix n n ℂ := I • ((1 - u) * M⁻¹) with hH
  have H_herm : H.IsHermitian := by
    set C : Matrix n n ℂ := I • (uᴴ - u) with hC
    have C_herm : C.IsHermitian := by
      show Cᴴ = C
      rw [hC, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def,
        conj_I, neg_smul, ← smul_neg, neg_sub]
    have CM : C = Mᴴ * (I • (1 - u)) := by
      rw [hC, hM, Matrix.mul_smul, conjTranspose_add, conjTranspose_one, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, uu]
      congr 1
      abel
    have e : H = (M⁻¹)ᴴ * C * M⁻¹ := by
      rw [CM, ← Matrix.mul_assoc (M⁻¹)ᴴ, ← conjTranspose_mul, mul_nonsing_inv _ M_det,
        conjTranspose_one, Matrix.one_mul, Matrix.smul_mul]
    rw [e]
    exact isHermitian_conjTranspose_mul_mul _ C_herm
  have H_mem : H ∈ blockDiagAlg ε := by
    have u_mem : u ∈ blockDiagAlg ε := (blockDiagAlg ε).smul_mem A_mem _
    exact (blockDiagAlg ε).smul_mem (mul_mem (sub_mem (one_mem _) u_mem)
      (blockDiagAlg.inv_mem (add_mem (one_mem _) u_mem))) _
  have relation : 1 + I • H = u * (1 - I • H) := by
    have IH : I • H = -((1 - u) * M⁻¹) := by rw [hH, smul_smul, I_mul_I, neg_one_smul]
    have MM : M * M⁻¹ = 1 := mul_nonsing_inv _ M_det
    have plus : 1 + I • H = (u + u) * M⁻¹ := by
      have e : u + u = M - (1 - u) := by rw [hM]; abel
      rw [IH, e, Matrix.sub_mul, MM, sub_eq_add_neg]
    have minus : 1 - I • H = (1 + 1) * M⁻¹ := by
      have e : (1 : Matrix n n ℂ) + 1 = M + (1 - u) := by rw [hM]; abel
      rw [IH, e, Matrix.add_mul, MM, sub_neg_eq_add]
    rw [plus, minus]
    simp only [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one]
  -- diagonalise `H`
  set V : Matrix n n ℂ := (H_herm.eigenvectorUnitary : Matrix n n ℂ) with hV
  set h : n → ℝ := H_herm.eigenvalues with hh
  have VhV : Vᴴ * V = 1 := Unitary.coe_star_mul_self H_herm.eigenvectorUnitary
  have VVh : V * Vᴴ = 1 := Unitary.coe_mul_star_self H_herm.eigenvectorUnitary
  have H_diag : H = V * diagonal (fun i ↦ (h i : ℂ)) * Vᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      H_herm.spectral_theorem
  have conj_mul (d e : n → ℂ) : V * diagonal d * Vᴴ * (V * diagonal e * Vᴴ)
      = V * diagonal (fun i ↦ d i * e i) * Vᴴ := by
    rw [← diagonal_mul_diagonal]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, VhV, Matrix.one_mul]
  have affine (c : ℂ) : 1 + c • H = V * diagonal (fun i ↦ 1 + c * h i) * Vᴴ := by
    have e : (diagonal fun i ↦ 1 + c * h i) = 1 + c • diagonal (fun i ↦ (h i : ℂ)) := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_add]
      rfl
    rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, VVh, Matrix.mul_smul, Matrix.smul_mul,
      ← H_diag]
  have den (i : n) : (1 : ℂ) - I * h i ≠ 0 := fun e ↦ by simpa using congrArg re e
  have u_diag : u = V * diagonal (fun i ↦ (1 + I * h i) / (1 - I * h i)) * Vᴴ := by
    have minus : 1 - I • H = V * diagonal (fun i ↦ 1 - I * h i) * Vᴴ := by
      rw [sub_eq_add_neg, ← neg_smul, affine]
      simp only [neg_mul, ← sub_eq_add_neg]
    have inv : (1 - I • H) * (V * diagonal (fun i ↦ (1 - I * h i)⁻¹) * Vᴴ) = 1 := by
      rw [minus, conj_mul]
      simp only [mul_inv_cancel₀ (den _), diagonal_one, Matrix.mul_one, VVh]
    calc u = u * (1 - I • H) * (V * diagonal (fun i ↦ (1 - I * h i)⁻¹) * Vᴴ) := by
          rw [Matrix.mul_assoc, inv, Matrix.mul_one]
      _ = _ := by
          rw [← relation, affine, conj_mul]
          simp only [div_eq_mul_inv]
  -- the logarithm
  set θ : ℝ → ℝ := fun x ↦ arg (-z) + 2 * Real.arctan x with hθ
  set X : Matrix n n ℂ := V * diagonal (fun i ↦ (θ (h i) : ℂ) * I) * Vᴴ with hX
  have exp_X : NormedSpace.exp X = A := by
    have Vinv : V⁻¹ = Vᴴ := inv_eq_left_inv VhV
    have V_unit : IsUnit V := (isUnit_iff_isUnit_det V).2 (isUnit_det_of_left_inverse VhV)
    have Au : A = (-z) • u := by
      rw [hu, smul_smul, neg_mul_neg, z_conj, one_smul]
    have z_exp : -z = cexp (arg (-z) * I) := by
      have := norm_mul_exp_arg_mul_I (-z)
      rw [norm_neg, z_norm, ofReal_one, one_mul] at this
      exact this.symm
    rw [hX, ← Vinv, Matrix.exp_conj V _ V_unit, Matrix.exp_diagonal, Au, u_diag, ← Vinv,
      ← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    refine congrArg (fun D ↦ V * D * V⁻¹) (congrArg diagonal (funext fun i ↦ ?_))
    rw [Pi.exp_apply, ← Complex.exp_eq_exp_ℂ, Pi.smul_apply, smul_eq_mul,
      New.cayley_eq_exp_arctan, z_exp, ← Complex.exp_add, ← z_exp, hθ]
    push_cast
    ring_nf
  -- `X` is a polynomial in `H`, hence block diagonal
  have X_mem : X ∈ blockDiagAlg ε := by
    let p : Polynomial ℂ := Lagrange.interpolate (Finset.univ.image h) (fun x : ℝ ↦ (x : ℂ))
      fun x ↦ (θ x : ℂ) * I
    have p_at (i : n) : p.eval (h i : ℂ) = (θ (h i) : ℂ) * I :=
      Lagrange.eval_interpolate_at_node _ (fun a _ b _ e ↦ ofReal_injective e)
        (Finset.mem_image_of_mem h (Finset.mem_univ i))
    have aeval_diag (d : n → ℂ) : aeval (diagonal d) p = diagonal fun i ↦ p.eval (d i) := by
      have e : aeval d p = fun i ↦ p.eval (d i) := by
        funext i
        rw [← Pi.evalAlgHom_apply ℂ (fun _ : n ↦ ℂ) i, ← aeval_algHom_apply,
          Pi.evalAlgHom_apply, coe_aeval_eq_eval]
      change aeval (diagonalAlgHom ℂ d) p = diagonalAlgHom ℂ fun i ↦ p.eval (d i)
      rw [aeval_algHom_apply, e]
    have X_poly : aeval H p = X := by
      set f := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) H_herm.eigenvectorUnitary with hf
      have f_apply (D : Matrix n n ℂ) : f D = V * D * Vᴴ := rfl
      have e := aeval_algHom_apply f.toAlgEquiv.toAlgHom (diagonal fun i ↦ (h i : ℂ)) p
      change aeval (f (diagonal fun i ↦ (h i : ℂ))) p
        = f (aeval (diagonal fun i ↦ (h i : ℂ)) p) at e
      rw [f_apply, f_apply, ← H_diag, aeval_diag] at e
      simp only [e, p_at, hX]
    rw [← X_poly, ← Polynomial.aeval_subalgebra_coe p (blockDiagAlg ε) ⟨H, H_mem⟩]
    exact SetLike.coe_mem _
  have X_skew : Xᴴ = -X := by
    have d : (diagonal fun i ↦ (θ (h i) : ℂ) * I)ᴴ = -diagonal fun i ↦ (θ (h i) : ℂ) * I := by
      rw [diagonal_conjTranspose, diagonal_neg]
      refine congrArg diagonal (funext fun i ↦ ?_)
      rw [Pi.star_apply, Complex.star_def, map_mul, conj_ofReal, conj_I, mul_neg]
    rw [hX, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, d,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have X_lie : X ∈ unitaryLie (signMatrix ε) := by
    change Xᴴ * signMatrix ε + signMatrix ε * X = 0
    rw [X_skew, Matrix.neg_mul, DiscreteSeries.mem_blockDiagAlg_iff_commute.1 X_mem,
      neg_add_cancel]
  exact ⟨⟨X, X_lie⟩, Subtype.ext (Units.ext exp_X), X_mem⟩

/-- Every element of `U(diag ε)` is a product of two exponentials. -/
theorem New.exists_eq_expU_mul_expU (g : USign ε) :
    ∃ X Y : unitaryLie (signMatrix ε), g = expU X * expU Y := by
  obtain ⟨k, p, -, hg, Y, hY⟩ := exists_polar g
  obtain ⟨X, hX, -⟩ := exists_expU_eq_maxCompactU k
  exact ⟨X, Y, hg.trans (by rw [← hX, ← hY])⟩

end ExpSurjective

/-! ## Holomorphic functions of weight u -/

namespace New

open Matrix Finset Complex Topology Circle Filter DiscreteSeries MeasureTheory Metric
  ComplexConjugate Norms.L2Operator ContinuousLinearMap U

variable {n Φ : Type} [Fintype n] [DecidableEq n] [Fintype Φ] (ε ε' : n → ℤˣ) (o : n → ℤ)

/-- The part of a matrix strictly below the diagonal for the order `o`, inside the blocks of `ε`. -/
@[simp]
noncomputable abbrev lowerMask : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  entryMask fun i j ↦ o j < o i ∧ ε i = ε j

/-- `X ↦ N - J Nᴴ J`, with `J = diag ε` and `N` the lower part of `X` plus `c` times its
diagonal. -/
noncomputable def lowerLiePart (c : ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (1 - mulLeftRight ℝ (Matrix n n ℂ) (signMatrix ε) (signMatrix ε) * starL' (A := Matrix n n ℂ) ℝ) *
    (lowerMask ε' o + c • entryMask Eq).restrictScalars ℝ

/-- The Lie algebra of `U(diag ε)`, entry by entry. -/
private lemma mem_unitaryLie_of_apply {X : Matrix n n ℂ}
    (h : ∀ i j : n, star (X j i) * (ε j : ℂ) + (ε i : ℂ) * X i j = 0) :
    X ∈ unitaryLie (signMatrix ε) := by
  change Xᴴ * signMatrix ε + signMatrix ε * X = 0
  ext i j
  rw [Matrix.add_apply, signMatrix, mul_diagonal, diagonal_mul, conjTranspose_apply,
    Matrix.zero_apply]
  exact h i j

/-- The values of `lowerLiePart` lie in the Lie algebra of `U(diag ε)`. -/
lemma lowerLiePart_mem_unitaryLie (c : ℂ) (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z ∈ unitaryLie (signMatrix ε) := by
  set N : Matrix n n ℂ := lowerMask ε' o Z + c • entryMask Eq Z with hN
  have entry (i j : n) : lowerLiePart ε ε' o c Z i j
      = N i j - (ε i : ℂ) * star (N j i) * (ε j : ℂ) := by
    have e : lowerLiePart ε ε' o c Z = N - signMatrix ε * Nᴴ * signMatrix ε := rfl
    rw [e, Matrix.sub_apply, signMatrix, mul_diagonal, diagonal_mul, conjTranspose_apply]
  have sq (i : n) : (ε i : ℂ) * (ε i : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self (ε i)
  refine mem_unitaryLie_of_apply ε fun i j ↦ ?_
  have real (i : n) : star ((ε i : ℤ) : ℂ) = ((ε i : ℤ) : ℂ) := by simp
  rw [entry, entry, star_sub, star_mul', star_mul', star_star, real, real]
  linear_combination (-(N i j) * (ε i : ℂ)) * sq j + (-(star (N j i)) * (ε j : ℂ)) * sq i

/-- A chart at `1` adapted to the triangular matrices: near `1` each block diagonal `y` is
`E (L (ψ y)) * (1 + (1 - L) (ψ y))` with the second factor triangular. -/
theorem exists_borel_chart (L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) {E : Matrix n n ℂ → Matrix n n ℂ}
    (E_deriv : HasStrictFDerivAt E (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 0)
    (E_zero : E 0 = 1) (hL_mem : ∀ Z : Matrix n n ℂ, E (L Z) ∈ blockDiagAlg ε)
    (hL_lower : ∀ Z : Matrix n n ℂ, lowerMask ε o (L Z) = lowerMask ε o Z) :
    ∃ ψ : Matrix n n ℂ → Matrix n n ℂ,
      (HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 ∧ ψ 1 = 0) ∧
      ∀ᶠ y : Matrix n n ℂ in 𝓝 1, y ∈ blockDiagAlg ε →
        letI a : Matrix n n ℂ := E (L (ψ y))
        letI b : Matrix n n ℂ := 1 + (1 - L) (ψ y)
        IsBorelMatrix o b ∧ (a ∈ blockDiagAlg ε ∧ b ∈ blockDiagAlg ε) ∧ y = a * b := by
  set P : Matrix n n ℂ → Matrix n n ℂ := fun Z ↦ E (L Z) * (1 + (1 - L) Z) with hP
  have P0 : P 0 = 1 := by simp [hP, E_zero]
  -- product rule: the derivative of the product map at `0` is `L + (1 - L)`
  have dP : HasStrictFDerivAt P
      (ContinuousLinearEquiv.refl ℝ (Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) 0 := by
    have d1 : HasStrictFDerivAt (fun Z ↦ E (L Z)) L 0 := by
      have h : HasStrictFDerivAt E (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) (L 0) := by
        rwa [map_zero]
      exact h.comp (0 : Matrix n n ℂ) L.hasStrictFDerivAt
    have d2 : HasStrictFDerivAt (fun Z ↦ 1 + (1 - L) Z) (1 - L) 0 :=
      (1 - L).hasStrictFDerivAt.const_add 1
    refine (d1.mul' d2).congr_fderiv (ContinuousLinearMap.ext fun Z ↦ ?_)
    simp [E_zero]
  set ψ := dP.localInverse P _ 0 with hψ
  have ψ1 : ψ 1 = 0 := by
    have h := dP.localInverse_apply_image
    rwa [P0] at h
  have dψ : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 := by
    have h := dP.to_localInverse.hasFDerivAt
    rw [P0] at h
    exact h
  have inverse : ∀ᶠ y in 𝓝 (1 : Matrix n n ℂ), P (ψ y) = y := by
    have h := dP.eventually_right_inverse
    rwa [P0] at h
  refine ⟨ψ, ⟨dψ, ψ1⟩, ?_⟩
  filter_upwards [inverse, Units.nhds (1 : (Matrix n n ℂ)ˣ)] with y y_eq y_unit y_mem
  set Z := ψ y with hZ
  have det_prod : (E (L Z)).det * (1 + (1 - L) Z).det ≠ 0 := by
    have h : y.det ≠ 0 := ((isUnit_iff_isUnit_det y).1 y_unit).ne_zero
    rwa [← y_eq, det_mul] at h
  obtain ⟨det_a, det_b⟩ := mul_ne_zero_iff.1 det_prod
  have b_mem : 1 + (1 - L) Z ∈ blockDiagAlg ε := by
    have e : 1 + (1 - L) Z = (E (L Z))⁻¹ * y := by
      rw [← y_eq]
      exact (nonsing_inv_mul_cancel_left _ _ det_a.isUnit).symm
    rw [e]
    exact mul_mem (blockDiagAlg.inv_mem (hL_mem Z)) y_mem
  refine ⟨⟨fun i j hij ↦ ?_, det_b⟩, ⟨hL_mem Z, b_mem⟩, y_eq.symm⟩
  by_cases same : ε i = ε j
  · have ne : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hij
    have low := congrFun₂ (hL_lower Z) i j
    change o j < o i at hij
    simp [hij, same] at low
    simp [ne, low]
  · exact mem_blockDiagAlg.1 b_mem i j same

variable {ε ε' : n → ℤˣ} {o : n → ℤ} {M X : Type*} [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A function whose derivatives along all real rays are given by a continuous family of complex
linear maps `D` is complex differentiable at `0`: estimate the integral of `D - D 0` along the
segment. -/
theorem hasFDerivAt_of_rays [CompleteSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → X)
    (D : E → E →L[ℂ] X) (hD_cont : Continuous D)
    (h_ray : ∀ (Y : E) (t : ℝ), HasDerivAt (fun s : ℝ ↦ f (s • Y)) (D (t • Y) Y) t) :
    HasFDerivAt f (D 0) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, close⟩ := Metric.continuousAt_iff.1 (hD_cont.continuousAt (x := 0)) c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with Y hY
  rw [mem_ball_zero_iff] at hY
  have cont : Continuous fun t : ℝ ↦ D (t • Y) Y := by fun_prop
  have error : ∫ t in (0 : ℝ)..1, (D (t • Y) Y - D 0 Y) = f (0 + Y) - f 0 - D 0 Y := by
    rw [intervalIntegral.integral_sub (cont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ h_ray Y t)
        (cont.intervalIntegrable _ _)]
    simp
  rw [← error]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c * ‖Y‖)
    fun t ht ↦ ?_).trans_eq (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have small : ‖t • Y‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hY
  have h := close (x := t • Y) (by rwa [dist_zero_right])
  rw [dist_eq_norm] at h
  rw [← ContinuousLinearMap.sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))

/-- The product of principal minors `weightMinors w` is continuous along a continuous family of
invertible matrices. -/
@[fun_prop]
theorem DiscreteSeries.continuous_weightMinors {X : Type*} {w : n → ℤ} [TopologicalSpace X]
    {f : X → Matrix n n ℂ} (hf : Continuous f) (h_det : ∀ a : X, (f a).det ≠ 0) :
    Continuous fun a : X ↦ weightMinors w (f a) := by
  have on_invertible : ContinuousOn (weightMinors w) {y : Matrix n n ℂ | y.det ≠ 0} :=
    fun y hy ↦ (analyticAt_weightMinors hy).continuousAt.continuousWithinAt
  exact on_invertible.comp_continuous hf h_det

/-- The squared norm of `weightMinors w` has a positive integral over `K`: it equals `1` at the
identity. -/
@[simp]
theorem kTypeNormSq_pos (w : HCParam ε) : 0 < w.kTypeNormSq := by
  have cont : Continuous fun k : maxCompactU ε ↦ ‖weightMinors w (k : USign ε)‖ ^ 2 := by
    fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])
  unfold HCParam.kTypeNormSq
  exact cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (.of_compactSpace _) (fun _ ↦ sq_nonneg _) (by simp)

/-- For `|s| = 1` the matrix `diag (s ^ o)` is invertible and triangular for the order `o`. -/
@[simp]
theorem isBorelMatrix_diagonal (s : Circle) :
    IsBorelMatrix o (diagonal fun i : n ↦ (s : ℂ) ^ o i) := by
  refine ⟨blockTriangular_diagonal _, ?_⟩
  rw [det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (Circle.coe_ne_zero s)

/-- Let `ε'` be `1` or `ε`. An element of `U(diag ε)` that is block diagonal for `ε'` is joined to
`1` by a real analytic path of such elements. -/
theorem exists_analytic_path (hε : ε' = 1 ∨ ε' = ε) (g : USign ε)
    (hg : (g : Matrix n n ℂ) ∈ blockDiagAlg ε') :
    ∃ c : ℝ → USign ε,
      c 0 = 1 ∧
      c 1 = g ∧
      (∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ ↦ (c s : Matrix n n ℂ)) t) ∧
      ∀ t : ℝ, (c t : Matrix n n ℂ) ∈ blockDiagAlg ε' := by
  have one_parameter (X : unitaryLie (signMatrix ε)) (t : ℝ) :
      AnalyticAt ℝ (fun s : ℝ ↦ (expU (s • X) : Matrix n n ℂ)) t := by
    have line : AnalyticAt ℝ (fun s : ℝ ↦ s • (X : Matrix n n ℂ)) t := by fun_prop
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) (t • (X : Matrix n n ℂ))).comp
      (f := fun s : ℝ ↦ s • (X : Matrix n n ℂ)) line
  have start (X : unitaryLie (signMatrix ε)) : expU ((0 : ℝ) • X) = 1 :=
    Subtype.ext (Units.ext (by simp))
  rcases hε with rfl | hε
  · obtain ⟨X, Y, e⟩ := exists_eq_expU_mul_expU g
    refine ⟨fun t ↦ expU (t • X) * expU (t • Y), ?_, ?_, fun t ↦ ?_, fun t ↦ mem_blockDiagAlg_one⟩
    · simp only [start, one_mul]
    · simp only [one_smul, ← e]
    · exact (one_parameter X t).mul (one_parameter Y t)
  · have hg' : (g : Matrix n n ℂ) ∈ blockDiagAlg ε := hε ▸ hg
    obtain ⟨X, e, X_mem⟩ := exists_expU_eq_maxCompactU ⟨g, mem_maxCompactU.2 hg'⟩
    refine ⟨fun t ↦ expU (t • X), start X, ?_, one_parameter X, fun t ↦ ?_⟩
    · simpa only [one_smul] using e
    · have h : Commute (X : Matrix n n ℂ) (signMatrix ε) :=
        DiscreteSeries.mem_blockDiagAlg_iff_commute.1 X_mem
      rw [hε]
      exact DiscreteSeries.mem_blockDiagAlg_iff_commute.2 (h.smul_left t).exp_left

/-- A function that is holomorphic of weight `u` (with no block condition) is continuous. -/
theorem IsHolOfWeight.continuous {u : Φ → n → ℤ} {F : (Φ → USign ε) → ℂ}
    (hF : IsHolOfWeight ε o u F) : Continuous F := by
  obtain ⟨F', hF'⟩ := hF
  have restrict (h : Φ → USign ε) :
      AnalyticAt ℂ F' (fun τ ↦ (h τ : Matrix n n ℂ)) ∧ F' (fun τ ↦ (h τ : Matrix n n ℂ)) = F h := by
    have one : ∀ _ : Φ, IsBorelMatrix o (1 : Matrix n n ℂ) := fun _ ↦
      ⟨blockTriangular_one, by simp⟩
    simpa [diagChar] using hF' h 1 one fun _ ↦ ⟨mem_blockDiagAlg_one, mem_blockDiagAlg_one⟩
  have e : F = fun h : Φ → USign ε ↦ F' fun τ ↦ (h τ : Matrix n n ℂ) :=
    funext fun h ↦ (restrict h).2.symm
  rw [e, continuous_iff_continuousAt]
  intro h
  have entries : Continuous fun h : Φ → USign ε ↦ fun τ ↦ (h τ : Matrix n n ℂ) := by fun_prop
  exact (restrict h).1.continuousAt.comp (f := fun h : Φ → USign ε ↦ fun τ ↦ (h τ : Matrix n n ℂ))
    entries.continuousAt

/-- A function of weight `u` transforms by the character `u` under right translation by the torus. -/
theorem IsHolOfWeight.apply_mul_diagTorus {u : Φ → n → ℤ} {F : (Φ → USign ε) → ℂ}
    (hF : IsHolOfWeight ε o u F) (h : Φ → USign ε) (t : n → Circle) :
    F (h * fun _ : Φ ↦ diagTorus ε t) = (∏ τ : Φ, ∏ i : n, (t i : ℂ) ^ u τ i) * F h := by
  obtain ⟨F', hF'⟩ := hF
  set d : Matrix n n ℂ := diagonal fun i ↦ (t i : ℂ) with hd
  have d_borel : IsBorelMatrix o d := by
    refine ⟨blockTriangular_diagonal _, ?_⟩
    rw [hd, det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ Circle.coe_ne_zero _
  have one : IsBorelMatrix o (1 : Matrix n n ℂ) := ⟨blockTriangular_one, by simp⟩
  have char (w : n → ℤ) : diagChar w d = ∏ i, (t i : ℂ) ^ w i := by simp [diagChar, hd]
  have as_column := (hF' h (fun _ ↦ d) (fun _ ↦ d_borel)
    fun _ ↦ ⟨mem_blockDiagAlg_one, mem_blockDiagAlg_one⟩).2
  have as_group := (hF' (h * fun _ ↦ diagTorus ε t) (fun _ ↦ 1) (fun _ ↦ one)
    fun _ ↦ ⟨mem_blockDiagAlg_one, mem_blockDiagAlg_one⟩).2
  have same : (fun τ ↦ ((h * fun _ : Φ ↦ diagTorus ε t) τ : Matrix n n ℂ) * 1)
      = fun τ ↦ (h τ : Matrix n n ℂ) * d := funext fun τ ↦ Matrix.mul_one _
  rw [same, as_column] at as_group
  have trivial_char : ∏ τ : Φ, diagChar (u τ) (1 : Matrix n n ℂ) = 1 := by simp [diagChar]
  rw [trivial_char, one_mul] at as_group
  rw [← as_group]
  exact congrArg (· * F h) (Finset.prod_congr rfl fun τ _ ↦ char (u τ))

/-- Products of principal minors of weights dominant in the blocks of `ε'` are holomorphic of that
weight: the extension is the same formula on matrices. -/
theorem isHolOfWeight_weightMinors {u : Φ → n → ℤ} (ho : o.Injective) (a : Matrix n n ℂ)
    (hu : ∀ τ : Φ, IsKDominant ε' o (u τ)) (ha_det : a.det ≠ 0) :
    IsHolOfWeight ε o u (fun g : Φ → USign ε ↦ ∏ τ : Φ, weightMinors (u τ) (a * g τ)) ε' := by
  refine ⟨fun z ↦ ∏ τ, weightMinors (u τ) (a * z τ), fun h b b_borel block ↦ ?_⟩
  have frame (τ : Φ) : (a * (h τ : Matrix n n ℂ)).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero ha_det (GeneralLinearGroup.det_ne_zero _)
  have sheared (τ : Φ) : (a * ((h τ : Matrix n n ℂ) * b τ)).det ≠ 0 := by
    rw [← Matrix.mul_assoc, det_mul]
    exact mul_ne_zero (frame τ) (b_borel τ).2
  constructor
  · refine Finset.analyticAt_fun_prod univ fun τ _ ↦ ?_
    have coordinate : AnalyticAt ℂ (fun z : Φ → Matrix n n ℂ ↦ a * z τ)
        (fun τ ↦ (h τ : Matrix n n ℂ) * b τ) :=
      analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Φ ↦ Matrix n n ℂ) τ).analyticAt _)
    exact (analyticAt_weightMinors (sheared τ)).comp
      (f := fun z : Φ → Matrix n n ℂ ↦ a * z τ) coordinate
  · change ∏ τ, weightMinors (u τ) (a * ((h τ : Matrix n n ℂ) * b τ))
      = (∏ τ, diagChar (u τ) (b τ)) * ∏ τ, weightMinors (u τ) (a * h τ)
    rw [← prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    rw [← Matrix.mul_assoc, (hu τ).weightMinors_mul_borel ho (frame τ) (block τ).2 (b_borel τ),
      mul_comm]

/-- An element of `U(diag ε)` that is triangular for an injective order is a diagonal matrix of
phases: a triangular frame with Gram matrix `diag ε` is orthogonal column by column. -/
theorem IsBorelMatrix.exists_eq_diagonal_exp (ho : o.Injective) {t : USign ε}
    (ht : IsBorelMatrix o t) :
    ∃ θ : n → ℝ, (t : Matrix n n ℂ) = diagonal fun i : n ↦ cexp (θ i * I) := by
  set T : Matrix n n ℂ := (t : Matrix n n ℂ) with hT
  have sign_ne (i : n) : (ε i : ℂ) ≠ 0 := by
    exact_mod_cast (ε i).ne_zero
  have gram (i j : n) : ∑ k, star (T k i) * (ε k : ℂ) * T k j
      = diagonal (fun i ↦ (ε i : ℂ)) i j := by
    have h : Tᴴ * signMatrix ε * T = signMatrix ε := mem_U.1 t.2
    have e := congrFun₂ h i j
    rw [Matrix.mul_apply, signMatrix] at e
    simpa only [mul_diagonal, conjTranspose_apply] using e
  have collapse (i : n) (column : ∀ k, k ≠ i → T k i = 0) (j : n) :
      star (T i i) * (ε i : ℂ) * T i j = diagonal (fun i ↦ (ε i : ℂ)) i j := by
    rw [← gram i j]
    refine (Fintype.sum_eq_single i fun k hk ↦ ?_).symm
    rw [column k hk, star_zero, zero_mul, zero_mul]
  have diag_ne (i : n) (column : ∀ k, k ≠ i → T k i = 0) : star (T i i) * (ε i : ℂ) ≠ 0 := by
    refine left_ne_zero_of_mul (b := T i i) ?_
    rw [collapse i column, diagonal_apply_eq]
    exact sign_ne i
  have rows : ∀ (N : ℕ) (i : n), #{k | o k < o i} = N →
      (∀ k, k ≠ i → T k i = 0) ∧ ∀ j, j ≠ i → T i j = 0 := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro i hi
      have column : ∀ k, k ≠ i → T k i = 0 := by
        intro k hk
        rcases lt_or_gt_of_ne (ho.ne hk) with earlier | later
        · have fewer : #{l | o l < o k} < N := by
            rw [← hi]
            refine card_lt_card (Finset.ssubset_iff_of_subset (fun l hl ↦ ?_) |>.2
              ⟨k, by simpa using earlier, by simp⟩)
            simp only [mem_filter, mem_univ, true_and] at hl ⊢
            exact hl.trans earlier
          exact (ih _ fewer k rfl).2 i hk.symm
        · exact ht.1 later
      refine ⟨column, fun j hj ↦ ?_⟩
      have h := collapse i column j
      rw [diagonal_apply_ne _ hj.symm] at h
      exact (mul_eq_zero.1 h).resolve_left (diag_ne i column)
  have unit (i : n) : ‖T i i‖ = 1 := by
    have h := collapse i (rows _ i rfl).1 i
    rw [diagonal_apply_eq] at h
    have h' : conj (T i i) * T i i = 1 := by
      refine mul_right_cancel₀ (sign_ne i) ?_
      rw [one_mul]
      conv_rhs => rw [← h]
      rw [Complex.star_def]
      ring
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq] at h'
    have h'' : ‖T i i‖ ^ 2 = 1 := by exact_mod_cast h'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h''
  refine ⟨fun i ↦ arg (T i i), ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have polar := norm_mul_exp_arg_mul_I (T i i)
    rw [unit i, ofReal_one, one_mul] at polar
    rw [diagonal_apply_eq, polar]
  · rw [diagonal_apply_ne _ hij]
    exact (rows _ i rfl).2 j (Ne.symm hij)

/-- A matrix block diagonal for `ε'` and upper triangular for `o` acts on a highest vector of weight
`u` (for `-o`) by the scalar `∑ a, u a * Y a a`. -/
theorem HCParam.IsKHighest.apply_triangular (ho : o.Injective) {ρ : GlModule n M} {u : n → ℤ}
    {x : M} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x) (Y : Matrix n n ℂ)
    (hY_block : Y ∈ blockDiagAlg ε') (hY_tri : Y.BlockTriangular o) :
    ρ Y x = (∑ a : n, u a * Y a a) • x := by
  have term (a b : n) : Y a b • ρ.E a b x = if a = b then (u a * Y a a) • x else 0 := by
    split_ifs with hab
    · subst hab
      rw [hx.1 a, smul_smul, mul_comm]
    by_cases same : ε' a = ε' b
    · rcases lt_or_gt_of_ne (ho.ne hab) with above | below
      · have raising : ρ.E a b x = 0 := hx.2 a b same (neg_lt_neg above)
        rw [raising, smul_zero]
      · rw [hY_tri below, zero_smul]
    · rw [mem_blockDiagAlg.1 hY_block a b same, zero_smul]
  rw [ρ.apply_eq_sum Y, LinearMap.sum_apply, sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, term, sum_ite_eq, mem_univ, if_true]

/-- Right multiplication by a triangular element of the group multiplies the coefficient of the
highest vector by the character: solve the linear ODE along the torus. -/
theorem HCParam.IsKHighest.coef_mul_triangular (ho : o.Injective) {ρ : GlModule n M} {u : n → ℤ}
    {x : M} {c : USign ε → M →ₗ[ℂ] X} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x)
    (hc : ρ.IsCoeffMap c) (h t : USign ε) (ht : IsBorelMatrix o t) :
    c (h * t) x = diagChar u t • c h x := by
  obtain ⟨θ, hθ⟩ := ht.exists_eq_diagonal_exp ho
  set D : Matrix n n ℂ := diagonal fun a ↦ (θ a : ℂ) * I with hD
  have D_lie : D ∈ unitaryLie (signMatrix ε) := by
    refine mem_unitaryLie_of_apply ε fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      rw [hD, diagonal_apply_eq, Complex.star_def, map_mul, conj_ofReal, conj_I]
      ring
    · rw [hD, diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij), star_zero, zero_mul,
        mul_zero, add_zero]
  let Y : unitaryLie (signMatrix ε) := ⟨D, D_lie⟩
  have exp_Y : expU Y = t := by
    refine Subtype.ext (Units.ext ?_)
    change NormedSpace.exp D = (t : Matrix n n ℂ)
    rw [hθ, hD, Matrix.exp_diagonal]
    refine congrArg diagonal (funext fun a ↦ ?_)
    rw [Pi.exp_apply, ← Complex.exp_eq_exp_ℂ]
  set r : ℂ := ∑ a : n, u a * ((θ a : ℂ) * I) with hr
  have eigen : ρ (Y : Matrix n n ℂ) x = r • x := by
    rw [hx.apply_triangular ho (Y : Matrix n n ℂ) (diagonal_mem_blockDiagAlg _)
      (blockTriangular_diagonal _)]
    simp [Y, hD, hr]
  let g : ℝ → X := fun s ↦ cexp (-((s : ℂ) * r)) • c (h * expU (s • Y)) x
  have flat (s : ℝ) : HasDerivAt g 0 s := by
    have factor : HasDerivAt (fun s : ℝ ↦ cexp (-((s : ℂ) * r)))
        (cexp (-((s : ℂ) * r)) * -r) s :=
      ((hasDerivAt_mul_const r).neg.cexp).comp_ofReal
    have orbit := hc h Y x s
    rw [eigen, map_smul] at orbit
    refine (factor.smul orbit).congr_deriv ?_
    rw [smul_smul, ← add_smul, mul_neg, add_neg_cancel, zero_smul]
  have const : g 1 = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (flat s).differentiableAt)
    (fun s ↦ (flat s).deriv) 1 0
  have start : h * expU ((0 : ℝ) • Y) = h := by
    have e : expU ((0 : ℝ) • Y) = 1 := Subtype.ext (Units.ext (by simp))
    rw [e, mul_one]
  have char : diagChar u (t : Matrix n n ℂ) = cexp r := by
    rw [hr, Complex.exp_sum, diagChar]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hθ, diagonal_apply_eq, ← Complex.exp_int_mul]
  simp only [g, start, one_smul, exp_Y, ofReal_one, ofReal_zero, one_mul, zero_mul, neg_zero,
    Complex.exp_zero] at const
  rw [char, ← const, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

/-- `diagChar u b • c h x` depends only on the product `h * b`. -/
theorem HCParam.IsKHighest.diagChar_smul_coeffMap_eq (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} {c : USign ε → M →ₗ[ℂ] X} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x)
    (hc : ρ.IsCoeffMap c) {h h' : USign ε} {b b' : Matrix n n ℂ} (hb : IsBorelMatrix o b)
    (hb' : IsBorelMatrix o b') (h_eq : (h' : Matrix n n ℂ) * b' = h * b) :
    diagChar u b' • c h' x = diagChar u b • c h x := by
  set t : USign ε := h⁻¹ * h' with ht
  have split : h' = h * t := by rw [ht, mul_inv_cancel_left]
  have tb : (t : Matrix n n ℂ) * b' = b := by
    refine h.val.isUnit.mul_left_cancel ?_
    rw [← h_eq, split, ← Matrix.mul_assoc]
    rfl
  have t_eq : (t : Matrix n n ℂ) = b * b'⁻¹ := by
    rw [← tb, mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hb'.2)]
  have t_borel : IsBorelMatrix o (t : Matrix n n ℂ) := by
    rw [t_eq]
    exact hb.mul hb'.inv
  have chars : diagChar u b = diagChar u b' * diagChar u (t : Matrix n n ℂ) := by
    rw [← tb]
    simp only [diagChar, ← prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [t_borel.mul_apply_diag ho hb', mul_zpow, mul_comm]
  rw [split, hx.coef_mul_triangular ho hc h t t_borel, smul_smul, chars]

variable [CompleteSpace X]

/-- The exponential of `N - J Nᴴ J` is block diagonal for `ε'`. -/
lemma exp_lowerLiePart_zero_mem_blockDiagAlg (Z : Matrix n n ℂ) :
    NormedSpace.exp (lowerLiePart ε ε' o 0 Z) ∈ blockDiagAlg ε' := by
  have inside : lowerLiePart ε ε' o 0 Z ∈ blockDiagAlg ε' := by
    refine mem_blockDiagAlg.2 fun i j differ ↦ ?_
    simp [lowerLiePart, signMatrix, differ, Ne.symm differ]
  exact DiscreteSeries.mem_blockDiagAlg_iff_commute.2
    (DiscreteSeries.mem_blockDiagAlg_iff_commute.1 inside : Commute _ (signMatrix ε')).exp_left

/-- On a highest vector `N - J Nᴴ J` acts as `N`: the upper part kills it. -/
lemma HCParam.IsKHighest.apply_lowerLiePart_zero (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x) (Y : Matrix n n ℂ) :
    ρ (lowerLiePart ε ε' o 0 Y) x = ρ (lowerMask ε' o Y) x := by
  set N : Matrix n n ℂ := lowerMask ε' o Y with hN
  set R : Matrix n n ℂ := signMatrix ε * Nᴴ * signMatrix ε with hR
  have split : lowerLiePart ε ε' o 0 Y = N - R := by
    simp [lowerLiePart, hN, hR, star_eq_conjTranspose]
  have entry (i j : n) : R i j = (ε i : ℂ) * star (N j i) * (ε j : ℂ) := by
    rw [hR, signMatrix, mul_diagonal, diagonal_mul, conjTranspose_apply]
  have vanish (i j : n) (h : ¬(o i < o j ∧ ε' j = ε' i)) : R i j = 0 := by
    have e : N j i = 0 := by simp [hN, h]
    rw [entry, e, star_zero, mul_zero, zero_mul]
  have kills : ρ R x = 0 := by
    rw [hx.apply_triangular ho R
      (mem_blockDiagAlg.2 fun i j differ ↦ vanish i j fun h ↦ differ h.2.symm)
      (fun i j hij ↦ vanish i j fun h ↦ lt_asymm h.1 hij)]
    refine (congrArg (· • x) (sum_eq_zero fun a _ ↦ ?_)).trans (zero_smul ℂ x)
    rw [vanish a a fun h ↦ lt_irrefl _ h.1, mul_zero]
  rw [split, map_sub, LinearMap.sub_apply, kills, sub_zero]

/-- `N - J Nᴴ J` and `Z` have the same lower part. -/
lemma lowerMask_lowerLiePart_zero (Z : Matrix n n ℂ) :
    lowerMask ε' o (lowerLiePart ε ε' o 0 Z) = lowerMask ε' o Z := by
  ext i j
  by_cases low : o j < o i ∧ ε' i = ε' j
  · have high : ¬o i < o j := lt_asymm low.1
    simp [lowerLiePart, signMatrix, low, high]
  · simp [low]

/-- `Z ↦ c (h * exp (N - J Nᴴ J)) x` is complex differentiable at `0`. -/
theorem HCParam.IsKHighest.differentiableAt_coeffMap_expU (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} {c : USign ε → M →ₗ[ℂ] X} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x)
    (hc : ρ.IsCoeffMap c) (hc_cont : ∀ y : M, Continuous fun h : USign ε ↦ c h y) (h : USign ε) :
    DifferentiableAt ℂ (fun Z : Matrix n n ℂ ↦
      c (h * expU ⟨lowerLiePart ε ε' o 0 Z, lowerLiePart_mem_unitaryLie ε ε' o 0 Z⟩) x) 0 := by
  let V (Z : Matrix n n ℂ) : unitaryLie (signMatrix ε) :=
    ⟨lowerLiePart ε ε' o 0 Z, lowerLiePart_mem_unitaryLie ε ε' o 0 Z⟩
  let pt (Z : Matrix n n ℂ) : USign ε := h * expU (V Z)
  let lin (Z : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] X := c (pt Z) ∘ₗ ρ.ρ.flip x
  let D (Z : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] X := (lin Z).toContinuousLinearMap ∘L lowerMask ε' o
  have pt_cont : Continuous pt := by fun_prop
  have D_cont : Continuous D :=
    continuous_clm_apply.2 fun Y ↦ (hc_cont (ρ (lowerMask ε' o Y) x)).comp pt_cont
  have ray (Y : Matrix n n ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ c (pt (s • Y)) x) (D (t • Y) Y) t := by
    have line (s : ℝ) : V (s • Y) = s • V Y := by
      refine Subtype.ext ?_
      change lowerLiePart ε ε' o 0 (s • Y) = s • lowerLiePart ε ε' o 0 Y
      rw [map_smul]
    have value : D (t • Y) Y = c (h * expU (t • V Y)) (ρ (V Y : Matrix n n ℂ) x) := by
      change c (pt (t • Y)) (ρ (lowerMask ε' o Y) x) = _
      rw [← hx.apply_lowerLiePart_zero (ε := ε) ho Y]
      simp only [pt, line]
      rfl
    have e : (fun s : ℝ ↦ c (pt (s • Y)) x) = fun s : ℝ ↦ c (h * expU (s • V Y)) x :=
      funext fun s ↦ by simp only [pt, line]
    rw [e, value]
    exact hc h (V Y) x t
  exact (hasFDerivAt_of_rays (fun Z ↦ c (pt Z) x) D D_cont ray).differentiableAt

/-- Coefficients of highest vectors are holomorphic of their weight. -/
theorem HCParam.IsKHighest.isHolOfWeight_coeffMap (ho : o.Injective) {ρ : Φ → GlModule n M}
    {u : Φ → n → ℤ} {x : Φ → M} {c : Φ → USign ε → M →ₗ[ℂ] X}
    (hx : ∀ τ : Φ, (toHCParam ε' (-o)).IsKHighest (ρ τ) (u τ) (x τ))
    (hc : ∀ τ : Φ, (ρ τ).IsCoeffMap (c τ)) (ℓ : ContinuousMultilinearMap ℂ (fun _ : Φ ↦ X) ℂ)
    (hc_cont : ∀ (τ : Φ) (y : M), Continuous fun h : USign ε ↦ c τ h y) :
    IsHolOfWeight ε o u (fun h : Φ → USign ε ↦ ℓ fun τ : Φ ↦ c τ (h τ) (x τ)) ε' := by
  classical
  -- `p` factorises the block diagonal part of `y` as group element times triangular matrix
  let Fac (y : Matrix n n ℂ) (p : USign ε × Matrix n n ℂ) : Prop :=
    IsBorelMatrix o p.2 ∧ ((p.1 : Matrix n n ℂ) ∈ blockDiagAlg ε' ∧ p.2 ∈ blockDiagAlg ε') ∧
      blockDiagPart ε' y = p.1 * p.2
  let ext (τ : Φ) (y : Matrix n n ℂ) : X :=
    if H : ∃ p, Fac y p then diagChar (u τ) H.choose.2 • c τ H.choose.1 (x τ) else 0
  have ext_eq (τ : Φ) (y : Matrix n n ℂ) (p : USign ε × Matrix n n ℂ) (hp : Fac y p) :
      ext τ y = diagChar (u τ) p.2 • c τ p.1 (x τ) := by
    have H : ∃ p, Fac y p := ⟨p, hp⟩
    simp only [ext, dif_pos H]
    exact (hx τ).diagChar_smul_coeffMap_eq ho (hc τ) hp.1 H.choose_spec.1
      (H.choose_spec.2.2.symm.trans hp.2.2)
  set V : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε ε' o 0 with hV
  obtain ⟨ψ, ⟨dψ, ψ1⟩, chart⟩ := exists_borel_chart ε' o V hasStrictFDerivAt_exp_zero
    NormedSpace.exp_zero exp_lowerLiePart_zero_mem_blockDiagAlg lowerMask_lowerLiePart_zero
  have dψC : HasFDerivAt ψ (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) 1 :=
    .of_isLittleO dψ.isLittleO
  have regular (τ : Φ) (y : Matrix n n ℂ) (p : USign ε × Matrix n n ℂ) (hp : Fac y p) :
      DifferentiableAt ℂ (ext τ) y ∧ ∀ᶠ y' in 𝓝 y, ∃ q, Fac y' q := by
    obtain ⟨h, b⟩ := p
    obtain ⟨b_borel, ⟨h_mem, b_mem⟩, y_eq⟩ := hp
    dsimp only at b_borel h_mem b_mem y_eq
    let back : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
      blockDiagPart ε' ∘L mulLeftRight ℂ (Matrix n n ℂ) (h : Matrix n n ℂ)⁻¹ b⁻¹
    have h_det : IsUnit (h : Matrix n n ℂ).det :=
      isUnit_iff_ne_zero.2 (GeneralLinearGroup.det_ne_zero _)
    have b_det : IsUnit b.det := isUnit_iff_ne_zero.2 b_borel.2
    have inside (z : Matrix n n ℂ) : blockDiagPart ε' ((h : Matrix n n ℂ)⁻¹ * z * b⁻¹)
        = (h : Matrix n n ℂ)⁻¹ * blockDiagPart ε' z * b⁻¹ := by
      rw [blockDiagPart_mul_right (blockDiagAlg.inv_mem b_mem),
        blockDiagPart_mul_left (blockDiagAlg.inv_mem h_mem)]
    have back_eq (z : Matrix n n ℂ) :
        back z = (h : Matrix n n ℂ)⁻¹ * blockDiagPart ε' z * b⁻¹ := inside z
    have back_y : back y = 1 := by
      rw [back_eq, y_eq, nonsing_inv_mul_cancel_left _ _ h_det, mul_nonsing_inv _ b_det]
    let pt (Z : Matrix n n ℂ) : USign ε :=
      h * expU ⟨V Z, lowerLiePart_mem_unitaryLie ε ε' o 0 Z⟩
    let tri (Z : Matrix n n ℂ) : Matrix n n ℂ := 1 + (1 - V) Z
    have near : ∀ᶠ y' in 𝓝 y, IsBorelMatrix o (tri (ψ (back y'))) ∧
        Fac y' (pt (ψ (back y')), tri (ψ (back y')) * b) := by
      have to_one : Tendsto back (𝓝 y) (𝓝 1) := back.continuous.tendsto' y 1 back_y
      filter_upwards [to_one.eventually chart] with y' hy'
      have back_mem : back y' ∈ blockDiagAlg ε' := blockDiagPart_mem _
      obtain ⟨tri_borel, ⟨exp_mem, tri_mem⟩, e⟩ := hy' back_mem
      refine ⟨tri_borel, tri_borel.mul b_borel, ⟨mul_mem h_mem exp_mem, mul_mem tri_mem b_mem⟩, ?_⟩
      have unshift : blockDiagPart ε' y' = (h : Matrix n n ℂ) * back y' * b := by
        rw [back_eq, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ h_det,
          nonsing_inv_mul_cancel_right _ _ b_det]
      change blockDiagPart ε' y' = ((h : Matrix n n ℂ) * NormedSpace.exp (V (ψ (back y'))))
        * (tri (ψ (back y')) * b)
      rw [unshift]
      conv_lhs => rw [e]
      simp only [tri, Matrix.mul_assoc]
    refine ⟨?_, near.mono fun y' hy' ↦ ⟨_, hy'.2⟩⟩
    let loc (Z : Matrix n n ℂ) : X :=
      (diagChar (u τ) (1 + Z) * diagChar (u τ) b) • c τ (pt Z) (x τ)
    have loc_diff : DifferentiableAt ℂ (loc ∘ ψ) (back y) := by
      rw [back_y]
      refine DifferentiableAt.comp 1 ?_ dψC.differentiableAt
      rw [ψ1]
      have char : DifferentiableAt ℂ
          (fun Z : Matrix n n ℂ ↦ diagChar (u τ) (1 + Z) * diagChar (u τ) b) 0 := by
        fun_prop (disch := simp) [diagChar]
      exact char.smul ((hx τ).differentiableAt_coeffMap_expU ho (hc τ) (hc_cont τ) h)
    have diag (Z : Matrix n n ℂ) (i : n) : tri Z i i = (1 + Z) i i := by
      simp [tri, hV, lowerLiePart, signMatrix]
    refine (loc_diff.comp y back.differentiableAt).congr_of_eventuallyEq (near.mono ?_)
    rintro y' ⟨tri_borel, fac⟩
    have chars : diagChar (u τ) (tri (ψ (back y')) * b)
        = diagChar (u τ) (1 + ψ (back y')) * diagChar (u τ) b := by
      simp only [diagChar, ← prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [tri_borel.mul_apply_diag ho b_borel, diag, mul_zpow]
    rw [ext_eq τ y' _ fac]
    change diagChar (u τ) (tri (ψ (back y')) * b) • c τ (pt (ψ (back y'))) (x τ) = loc (ψ (back y'))
    rw [chars]
  refine ⟨fun z ↦ ℓ fun τ ↦ ext τ (z τ), fun h b b_borel block ↦ ?_⟩
  have fac (τ : Φ) : Fac ((h τ : Matrix n n ℂ) * b τ) (h τ, b τ) :=
    ⟨b_borel τ, block τ, blockDiagPart_of_mem (mul_mem (block τ).1 (block τ).2)⟩
  constructor
  · refine analyticAt_of_eventually_differentiableAt ?_
    have each (τ : Φ) : ∀ᶠ y in 𝓝 ((h τ : Matrix n n ℂ) * b τ), DifferentiableAt ℂ (ext τ) y :=
      (regular τ _ _ (fac τ)).2.mono fun y ⟨q, hq⟩ ↦ (regular τ y q hq).1
    have all : ∀ᶠ z in 𝓝 (fun τ ↦ (h τ : Matrix n n ℂ) * b τ),
        ∀ τ, DifferentiableAt ℂ (ext τ) (z τ) :=
      eventually_all.2 fun τ ↦ (continuous_apply τ).continuousAt.eventually (each τ)
    refine all.mono fun z hz ↦ ?_
    have tuple : DifferentiableAt ℂ (fun z : Φ → Matrix n n ℂ ↦ fun τ ↦ ext τ (z τ)) z :=
      differentiableAt_pi.2 fun τ ↦ (hz τ).comp z (differentiableAt_apply τ z)
    exact ℓ.analyticAt.differentiableAt.comp z tuple
  · change (ℓ fun τ ↦ ext τ ((h τ : Matrix n n ℂ) * b τ))
      = (∏ τ, diagChar (u τ) (b τ)) * ℓ fun τ ↦ c τ (h τ) (x τ)
    have values : (fun τ ↦ ext τ ((h τ : Matrix n n ℂ) * b τ))
        = fun τ ↦ diagChar (u τ) (b τ) • c τ (h τ) (x τ) :=
      funext fun τ ↦ ext_eq τ _ _ (fac τ)
    rw [values, ℓ.map_smul_univ, smul_eq_mul]

variable (ε o) in
/-- The translates of `x` by the circle `diag (s ^ o)` factor through an entire curve `A` from `1`
and a fixed block diagonal triangular `b`. -/
structure IsCircleFactorization (w : n → ℤ) (x : Matrix n n ℂ) (A : ℂ → Matrix n n ℂ)
    (b : Matrix n n ℂ) : Prop where
  /-- `b` is block diagonal for `ε`. -/
  mem_blockDiagAlg : b ∈ blockDiagAlg ε
  /-- `b` is invertible and triangular for the order `o`. -/
  isBorelMatrix : IsBorelMatrix o b
  /-- `A` is entire. -/
  analyticAt : ∀ s : ℂ, AnalyticAt ℂ A s
  /-- `A` starts at the identity. -/
  apply_zero : A 0 = 1
  /-- The product of minors `weightMinors w x` is `∏ i, b i i ^ w i`. -/
  weightMinors_eq : weightMinors w x = diagChar w b
  /-- The factorisation on the unit circle. -/
  diagonal_mul_eq : ∀ s : Circle,
    diagonal (fun i : n ↦ (s : ℂ) ^ o i) * x = A s * (diagonal (fun i : n ↦ (s : ℂ) ^ o i) * b)

/-- Conjugation by `diag (s ^ o)` multiplies a lower entry `(i, j)` by `s ^ (o i - o j)`. -/
lemma diagonal_mul_one_add_lowerMask (s : Circle) (Z : Matrix n n ℂ) :
    diagonal (fun i : n ↦ (s : ℂ) ^ o i) * (1 + lowerMask ε o Z) =
      (1 + of fun i j : n ↦ (s : ℂ) ^ (o i - o j).toNat * lowerMask ε o Z i j) *
        diagonal fun i : n ↦ (s : ℂ) ^ o i := by
  set d : n → ℂ := fun i ↦ (s : ℂ) ^ o i with hd
  set N : Matrix n n ℂ := lowerMask ε o Z with hN
  have move : diagonal d * N
      = (of fun i j : n ↦ (s : ℂ) ^ (o i - o j).toNat * N i j) * diagonal d := by
    ext i j
    rw [diagonal_mul, mul_diagonal, of_apply]
    by_cases low : o j < o i ∧ ε i = ε j
    · have power : d i = (s : ℂ) ^ (o i - o j).toNat * d j := by
        have nonneg : ((o i - o j).toNat : ℤ) = o i - o j := Int.toNat_of_nonneg (by omega)
        simp only [hd]
        rw [← zpow_natCast, nonneg, ← zpow_add₀ (Circle.coe_ne_zero s), sub_add_cancel]
      rw [power]
      ring
    · have zero : N i j = 0 := by simp [hN, low]
      rw [zero, mul_zero, mul_zero, zero_mul]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, move]

/-- `1 + lowerMask ε o Z` is unipotent and triangular for the order `-o`. -/
lemma isBorelMatrix_one_add_lowerMask (ho : o.Injective) (Z : Matrix n n ℂ) :
    IsBorelMatrix (-o) (1 + lowerMask ε o Z) := by
  have tri : (1 + lowerMask ε o Z).BlockTriangular (-o) := by
    intro i j hij
    have up : o i < o j := neg_lt_neg_iff.1 hij
    have ne : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ up
    simp [ne, lt_asymm up]
  have inj : (-o).Injective := fun a b h ↦ ho (neg_injective h)
  refine ⟨tri, ?_⟩
  rw [det_eq_prod_diag_of_blockTriangular inj tri, Finset.prod_eq_one fun i _ ↦ ?_]
  · exact one_ne_zero
  · simp

/-- Each block diagonal `x` near `1` has a circle factorisation whose curve maps the closed unit
disc into a given neighbourhood `P` of `1`. -/
lemma eventually_exists_isCircleFactorization (ho : o.Injective) {w : n → ℤ}
    {P : Set (Matrix n n ℂ)} (hw : IsKDominant ε o w) (hP : P ∈ 𝓝 1) :
    ∀ᶠ x : Matrix n n ℂ in 𝓝 1, x ∈ blockDiagAlg ε →
      ∃ (A : ℂ → Matrix n n ℂ) (b : Matrix n n ℂ),
        IsCircleFactorization ε o w x A b ∧ ∀ s ∈ closedBall (0 : ℂ) 1, A s ∈ P := by
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (lowerMask ε o).restrictScalars ℝ with hL
  have mem (Z : Matrix n n ℂ) : 1 + L Z ∈ blockDiagAlg ε := by
    refine add_mem (one_mem _) (mem_blockDiagAlg.2 fun i j differ ↦ ?_)
    simp [hL, differ]
  have idem (Z : Matrix n n ℂ) : lowerMask ε o (L Z) = lowerMask ε o Z := by
    ext i j
    by_cases low : o j < o i ∧ ε i = ε j <;> simp [hL, low]
  have dE : HasStrictFDerivAt (fun Z : Matrix n n ℂ ↦ 1 + Z)
      (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 0 := (hasStrictFDerivAt_id 0).const_add 1
  obtain ⟨ψ, ⟨dψ, ψ1⟩, chart⟩ := exists_borel_chart ε o L dE (add_zero 1) mem idem
  let curve (Z : Matrix n n ℂ) (s : ℂ) : Matrix n n ℂ :=
    1 + of fun i j ↦ s ^ (o i - o j).toNat * lowerMask ε o Z i j
  have at_zero (s : ℂ) : curve 0 s = 1 := by
    ext i j
    simp [curve]
  have small : ∀ᶠ Z in 𝓝 (0 : Matrix n n ℂ), ∀ s ∈ closedBall (0 : ℂ) 1, curve Z s ∈ P := by
    refine (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually fun s _ ↦ ?_
    have cont : Continuous fun q : Matrix n n ℂ × ℂ ↦ curve q.1 q.2 := by
      refine continuous_const.add (continuous_matrix fun i j ↦ ?_)
      exact (continuous_snd.pow _).mul
        (((lowerMask ε o).continuous.comp continuous_fst).matrix_elem i j)
    refine cont.continuousAt.preimage_mem_nhds ?_
    change P ∈ 𝓝 (curve 0 s)
    rwa [at_zero]
  have small' : ∀ᶠ x in 𝓝 (1 : Matrix n n ℂ), ∀ s ∈ closedBall (0 : ℂ) 1, curve (ψ x) s ∈ P := by
    have h : Tendsto ψ (𝓝 1) (𝓝 0) := ψ1 ▸ dψ.continuousAt.tendsto
    exact h.eventually small
  filter_upwards [chart, small'] with x hx inP x_mem
  obtain ⟨b_borel, ⟨a_mem, b_mem⟩, x_eq⟩ := hx x_mem
  set Z := ψ x with hZ
  set b : Matrix n n ℂ := 1 + (1 - L) Z with hb
  refine ⟨curve Z, b, ⟨b_mem, b_borel, fun s ↦ ?_, ?_, ?_, fun s ↦ ?_⟩, inP⟩
  · refine Differentiable.analyticAt ?_ s
    refine differentiable_pi.2 fun i ↦ differentiable_pi.2 fun j ↦ ?_
    change Differentiable ℂ fun s : ℂ ↦
      (1 : Matrix n n ℂ) i j + s ^ (o i - o j).toNat * lowerMask ε o Z i j
    fun_prop
  · ext i j
    by_cases low : o j < o i ∧ ε i = ε j
    · have pos : (o i - o j).toNat ≠ 0 := by
        have := low.1
        omega
      simp [curve, zero_pow pos]
    · simp [curve, low]
  · have a_borel : IsBorelMatrix (-o) (1 + L Z) := isBorelMatrix_one_add_lowerMask (ε := ε) ho Z
    have a_diag : diagChar w (1 + L Z) = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have e : (1 + L Z) i i = 1 := by simp [hL]
      rw [e, one_zpow]
    have b_minors : weightMinors w b = diagChar w b := by
      have h := hw.weightMinors_mul_borel ho (x := 1) (by simp) b_mem b_borel
      have one : weightMinors w (1 : Matrix n n ℂ) = 1 := by simp
      rwa [Matrix.one_mul, one, one_mul] at h
    conv_lhs => rw [x_eq]
    rw [← hb, hw.weightMinors_oppBorel_mul ho b_borel.2 a_mem a_borel, a_diag, one_mul, b_minors]
  · have e : x = (1 + lowerMask ε o Z) * b := x_eq
    conv_lhs => rw [e, ← Matrix.mul_assoc, diagonal_mul_one_add_lowerMask]
    rw [Matrix.mul_assoc]

/-- The circle mean at a point with a circle factorisation is the value at the centre of the disc,
by Cauchy's formula. -/
theorem circle_mean_of_isCircleFactorization (ho : o.Injective) {u : Φ → n → ℤ}
    {F : (Φ → USign ε) → ℂ} {F' : (Φ → Matrix n n ℂ) → ℂ}
    (hF' : ∀ (h : Φ → USign ε) (b : Φ → Matrix n n ℂ), (∀ τ : Φ, IsBorelMatrix o (b τ)) →
      (∀ τ : Φ, (h τ : Matrix n n ℂ) ∈ blockDiagAlg ε' ∧ b τ ∈ blockDiagAlg ε') →
      F' (fun τ : Φ ↦ h τ * b τ) = (∏ τ : Φ, diagChar (u τ) (b τ)) * F h)
    {g : Φ → USign ε} (hg : ∀ τ : Φ, (g τ : Matrix n n ℂ) ∈ blockDiagAlg ε')
    {A : Φ → ℂ → Matrix n n ℂ} {b : Φ → Matrix n n ℂ}
    (h_factor : ∀ τ : Φ, IsCircleFactorization ε' o (u τ) (g τ) (A τ) (b τ))
    (hA : ∀ s ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F' fun τ : Φ ↦ A τ s)
    {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
    ∫ θ : UnitAddCircle,
        F (fun τ : Φ ↦ diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
          ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle) =
      q 0 * (∏ τ : Φ, weightMinors (u τ) (g τ)) * F 1 := by
  set β : ℂ := ∏ τ, diagChar (u τ) (b τ) with hβ
  have minors : ∏ τ, weightMinors (u τ) (g τ) = β :=
    Finset.prod_congr rfl fun τ _ ↦ (h_factor τ).weightMinors_eq
  have centre : F' (fun τ ↦ A τ 0) = F 1 := by
    have one : ∀ _ : Φ, IsBorelMatrix o (1 : Matrix n n ℂ) := fun _ ↦
      ⟨blockTriangular_one, by simp⟩
    have h := hF' 1 1 one fun _ ↦ ⟨one_mem _, one_mem _⟩
    have e : (fun τ ↦ A τ 0) = fun τ : Φ ↦
        ((1 : Φ → USign ε) τ : Matrix n n ℂ) * (1 : Φ → Matrix n n ℂ) τ :=
      funext fun τ ↦ by
        rw [(h_factor τ).apply_zero]
        exact (Matrix.one_mul _).symm
    rw [e, h]
    simp [diagChar]
  have boundary (s : Circle) : F (fun τ ↦ diagTorus ε (fun i ↦ s ^ o i) * g τ)
        * (∏ τ, ∏ i, ((s : ℂ) ^ o i) ^ u τ i)⁻¹ = β * F' fun τ ↦ A τ s := by
    set d : Matrix n n ℂ := diagonal fun i ↦ (s : ℂ) ^ o i with hd
    set χ : ℂ := ∏ τ, ∏ i, ((s : ℂ) ^ o i) ^ u τ i with hχ
    have χ_ne : χ ≠ 0 := prod_ne_zero_iff.2 fun τ _ ↦ prod_ne_zero_iff.2 fun i _ ↦
      zpow_ne_zero _ (zpow_ne_zero _ (Circle.coe_ne_zero s))
    have β_ne : β ≠ 0 := prod_ne_zero_iff.2 fun τ _ ↦ prod_ne_zero_iff.2 fun i _ ↦
      zpow_ne_zero _ ((h_factor τ).isBorelMatrix.diag_ne_zero ho i)
    have db (τ : Φ) : IsBorelMatrix o (d * b τ) :=
      (isBorelMatrix_diagonal s).mul (h_factor τ).isBorelMatrix
    have d_mem : d ∈ blockDiagAlg ε' := diagonal_mem_blockDiagAlg _
    let dg (τ : Φ) : USign ε := diagTorus ε (fun i ↦ s ^ o i) * g τ
    have dg_val (τ : Φ) : (dg τ : Matrix n n ℂ) = d * g τ := by
      have e : (diagTorus ε (fun i ↦ s ^ o i) : Matrix n n ℂ) = d :=
        congrArg diagonal (funext fun i ↦ by simp)
      rw [← e]
      rfl
    have blocks (τ : Φ) : (dg τ : Matrix n n ℂ) ∈ blockDiagAlg ε'
        ∧ (d * b τ)⁻¹ ∈ blockDiagAlg ε' := by
      refine ⟨?_, blockDiagAlg.inv_mem (mul_mem d_mem (h_factor τ).mem_blockDiagAlg)⟩
      rw [dg_val]
      exact mul_mem d_mem (hg τ)
    have curve (τ : Φ) : (dg τ : Matrix n n ℂ) * (d * b τ)⁻¹ = A τ s := by
      rw [dg_val, (h_factor τ).diagonal_mul_eq s,
        mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 (db τ).2)]
    have char (τ : Φ) : diagChar (u τ) (d * b τ)⁻¹
        = (diagChar (u τ) (b τ))⁻¹ * (∏ i, ((s : ℂ) ^ o i) ^ u τ i)⁻¹ := by
      simp only [diagChar, ← prod_inv_distrib, ← prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have e : (d * b τ) i i = (s : ℂ) ^ o i * b τ i i := by rw [hd, diagonal_mul]
      rw [(db τ).inv_apply_diag ho, e, inv_zpow, mul_zpow, mul_inv, mul_comm]
    have h := hF' dg (fun τ ↦ (d * b τ)⁻¹) (fun τ ↦ (db τ).inv) blocks
    have chars : ∏ τ, diagChar (u τ) (d * b τ)⁻¹ = β⁻¹ * χ⁻¹ := by
      rw [prod_congr rfl fun τ _ ↦ char τ, prod_mul_distrib, prod_inv_distrib, prod_inv_distrib]
    simp only [curve, chars] at h
    rw [h]
    change F dg * χ⁻¹ = β * (β⁻¹ * χ⁻¹ * F dg)
    field_simp
  have holo : AnalyticOnNhd ℂ (fun s ↦ q s * (β * F' fun τ ↦ A τ s)) (closedBall 0 1) := by
    intro s hs
    have curves : AnalyticAt ℂ (fun s ↦ fun τ ↦ A τ s) s :=
      AnalyticAt.pi fun τ ↦ (h_factor τ).analyticAt s
    exact (hq s hs).mul (analyticAt_const.mul
      ((hA s hs).comp (f := fun s ↦ fun τ ↦ A τ s) curves))
  have integrand (θ : UnitAddCircle) :
      F (fun τ : Φ ↦ diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
          ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle)
        = q θ.toCircle * (β * F' fun τ ↦ A τ θ.toCircle) := by
    rw [← boundary, ← mul_assoc, mul_comm]
  simp only [integrand]
  rw [integral_comp_toCircle_eq_apply_zero (f := fun s ↦ q s * (β * F' fun τ ↦ A τ s))
    holo.differentiableOn, centre, minors, mul_assoc]

/-- The mean over the circle `diag (s ^ o)` of a function of weight `u`: prove it near `1` by the
mean value property and continue analytically along paths. -/
theorem IsHolOfWeight.circle_mean_weightMinors (ho : o.Injective) {u : Φ → n → ℤ}
    {F : (Φ → USign ε) → ℂ} {g : Φ → USign ε} (hF : IsHolOfWeight ε o u F ε')
    (hε : ε' = 1 ∨ ε' = ε) (hu : ∀ τ : Φ, IsKDominant ε' o (u τ))
    (hg : ∀ τ : Φ, (g τ : Matrix n n ℂ) ∈ blockDiagAlg ε')
    (q : ℂ → ℂ) (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
    ∫ θ : UnitAddCircle,
        F (fun τ : Φ ↦ diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
          ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle) =
      q 0 * (∏ τ : Φ, weightMinors (u τ) (g τ)) * F 1 := by
  choose γ γ0 γ1 γ_an γ_mem using fun τ : Φ ↦ exists_analytic_path hε (g τ) (hg τ)
  obtain ⟨F', hF'⟩ := hF
  set d : Circle → Matrix n n ℂ := fun s ↦ diagonal fun i ↦ (s : ℂ) ^ o i with hd
  set W : ℂ → ℂ := fun s ↦ (∏ τ : Φ, ∏ i : n, (s ^ o i) ^ u τ i)⁻¹ * q s with hW
  have one : IsBorelMatrix o (1 : Matrix n n ℂ) := ⟨blockTriangular_one, by simp⟩
  have translate (s : Circle) (t : ℝ) : AnalyticAt ℂ F' (fun τ ↦ d s * γ τ t) ∧
      F' (fun τ ↦ d s * γ τ t) = F fun τ ↦ diagTorus ε (fun i ↦ s ^ o i) * γ τ t := by
    have val (τ : Φ) : ((diagTorus ε (fun i ↦ s ^ o i) * γ τ t : USign ε) : Matrix n n ℂ)
        = d s * γ τ t := by
      have e : (diagTorus ε (fun i ↦ s ^ o i) : Matrix n n ℂ) = d s :=
        congrArg diagonal (funext fun i ↦ by simp)
      rw [← e]
      rfl
    have h := hF' (fun τ ↦ diagTorus ε (fun i ↦ s ^ o i) * γ τ t) 1 (fun _ ↦ one) fun τ ↦ by
      refine ⟨?_, one_mem _⟩
      rw [val]
      exact mul_mem (diagonal_mem_blockDiagAlg _) (γ_mem τ t)
    have trivial_char : ∏ τ : Φ, diagChar (u τ) (1 : Matrix n n ℂ) = 1 := by simp [diagChar]
    simpa only [val, Pi.one_apply, Matrix.mul_one, trivial_char, one_mul] using h
  set mean : ℝ → ℂ := fun t ↦
    ∫ θ : UnitAddCircle, F' (fun τ ↦ d θ.toCircle * γ τ t) * W θ.toCircle with hmean
  set value : ℝ → ℂ := fun t ↦ q 0 * (∏ τ, weightMinors (u τ) (γ τ t)) * F 1 with hvalue
  have mean_an : AnalyticOnNhd ℝ mean Set.univ := by
    intro t _
    have data : Continuous fun θ : UnitAddCircle ↦
        ((fun _ : Φ ↦ d θ.toCircle), W θ.toCircle) := by
      have ne (θ : UnitAddCircle) (i : n) : (θ.toCircle : ℂ) ^ o i ≠ 0 :=
        zpow_ne_zero _ (Circle.coe_ne_zero _)
      have base : Continuous fun θ : UnitAddCircle ↦ (θ.toCircle : ℂ) :=
        continuous_subtype_val.comp AddCircle.continuous_toCircle
      have powers (i : n) : Continuous fun θ : UnitAddCircle ↦ (θ.toCircle : ℂ) ^ o i :=
        base.zpow₀ _ fun θ ↦ Or.inl (Circle.coe_ne_zero _)
      refine (continuous_pi fun _ ↦ Continuous.matrix_diagonal (continuous_pi powers)).prodMk ?_
      have char : Continuous fun θ : UnitAddCircle ↦
          ∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i :=
        continuous_finsetProd _ fun τ _ ↦ continuous_finsetProd _ fun i _ ↦
          (powers i).zpow₀ _ fun θ ↦ Or.inl (ne θ i)
      have q_cont : Continuous fun θ : UnitAddCircle ↦ q θ.toCircle :=
        hq.continuousOn.comp_continuous base fun θ ↦ by simp
      exact (char.inv₀ fun θ ↦ prod_ne_zero_iff.2 fun τ _ ↦ prod_ne_zero_iff.2 fun i _ ↦
        zpow_ne_zero _ (ne θ i)).mul q_cont
    have joint (θ : UnitAddCircle) : AnalyticAt ℂ
        (fun z : (Φ → Matrix n n ℂ) × ((Φ → Matrix n n ℂ) × ℂ) ↦
          F' (fun τ ↦ z.2.1 τ * z.1 τ) * z.2.2)
        ((fun τ ↦ (γ τ t : Matrix n n ℂ)), ((fun _ : Φ ↦ d θ.toCircle), W θ.toCircle)) := by
      have product : AnalyticAt ℂ
          (fun z : (Φ → Matrix n n ℂ) × ((Φ → Matrix n n ℂ) × ℂ) ↦ fun τ ↦ z.2.1 τ * z.1 τ)
          ((fun τ ↦ (γ τ t : Matrix n n ℂ)), ((fun _ : Φ ↦ d θ.toCircle), W θ.toCircle)) := by
        refine AnalyticAt.pi fun τ ↦ AnalyticAt.mul ?_ ?_
        · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Φ ↦ Matrix n n ℂ) τ).analyticAt
            _).comp (analyticAt_fst.comp analyticAt_snd)
        · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Φ ↦ Matrix n n ℂ) τ).analyticAt
            _).comp analyticAt_fst
      exact ((translate θ.toCircle t).1.comp_of_eq product rfl).mul
        (analyticAt_snd.comp analyticAt_snd)
    have integral : AnalyticAt ℂ (fun z : Φ → Matrix n n ℂ ↦
        ∫ θ : UnitAddCircle, F' (fun τ ↦ d θ.toCircle * z τ) * W θ.toCircle)
        (fun τ ↦ (γ τ t : Matrix n n ℂ)) :=
      (IsAnalyticFamily.of_analyticAt data _ joint).analyticAt_integral volume
    have paths : AnalyticAt ℝ (fun t : ℝ ↦ fun τ ↦ (γ τ t : Matrix n n ℂ)) t :=
      AnalyticAt.pi fun τ ↦ γ_an τ t
    exact (integral.restrictScalars (𝕜 := ℝ)).comp
      (f := fun t : ℝ ↦ fun τ ↦ (γ τ t : Matrix n n ℂ)) paths
  have value_an : AnalyticOnNhd ℝ value Set.univ := by
    intro t _
    refine (analyticAt_const.mul
      (Finset.analyticAt_fun_prod univ fun τ _ ↦ ?_)).mul analyticAt_const
    exact ((analyticAt_weightMinors (GeneralLinearGroup.det_ne_zero (γ τ t).val)).restrictScalars
      (𝕜 := ℝ)).comp (f := fun t : ℝ ↦ (γ τ t : Matrix n n ℂ)) (γ_an τ t)
  have near : mean =ᶠ[𝓝 0] value := by
    have at_one : AnalyticAt ℂ F' fun _ ↦ (1 : Matrix n n ℂ) := by
      have h := (hF' 1 1 (fun _ ↦ one) fun _ ↦ ⟨one_mem _, one_mem _⟩).1
      have e : (fun τ : Φ ↦ ((1 : Φ → USign ε) τ : Matrix n n ℂ) * (1 : Φ → Matrix n n ℂ) τ)
          = fun _ ↦ 1 := funext fun τ ↦ Matrix.one_mul _
      rwa [e] at h
    have domain : {z : Φ → Matrix n n ℂ | AnalyticAt ℂ F' z} ∈ 𝓝 fun _ ↦ 1 :=
      at_one.eventually_analyticAt
    rw [nhds_pi, Filter.mem_pi'] at domain
    obtain ⟨T, V, hV, V_an⟩ := domain
    have factor (τ : Φ) : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ (A : ℂ → Matrix n n ℂ) (b : Matrix n n ℂ),
        IsCircleFactorization ε' o (u τ) (γ τ t) A b ∧ ∀ s ∈ closedBall (0 : ℂ) 1, A s ∈ V τ := by
      have start : Tendsto (fun t ↦ (γ τ t : Matrix n n ℂ)) (𝓝 0) (𝓝 1) := by
        have h := (γ_an τ 0).continuousAt.tendsto
        have e : (γ τ 0 : Matrix n n ℂ) = 1 := by rw [γ0]; rfl
        rwa [e] at h
      exact (start.eventually (eventually_exists_isCircleFactorization ho (hu τ) (hV τ))).mono
        fun t ht ↦ ht (γ_mem τ t)
    filter_upwards [eventually_all.2 factor] with t ht
    choose A b fac inside using ht
    have h := circle_mean_of_isCircleFactorization ho (fun h b hb mem ↦ (hF' h b hb mem).2)
      (g := fun τ ↦ γ τ t) (fun τ ↦ γ_mem τ t) fac
      (fun s hs ↦ V_an fun τ _ ↦ inside τ s hs) hq
    simp only [hmean, hvalue, hW, fun s t ↦ (translate s t).2]
    exact h
  have everywhere : mean = value := mean_an.eq_of_eventuallyEq value_an (z₀ := 0) near
  have h := congrFun everywhere 1
  simpa only [hmean, hvalue, hW, fun s t ↦ (translate s t).2, γ1] using h

/-- The reproducing property: integrating `F` against `conj (weightMinors w)` over the compact
group returns `F 1` times the squared norm. -/
theorem IsHolOfWeight.integral_mul_conj_weightMinors {F : (Unit → USign ε) → ℂ} (ho : o.Injective)
    {w : HCParam ε} (hw : IsKDominant ε o w) (hF : IsHolOfWeight ε o (fun _ : Unit ↦ w) F ε)
    (F_cont : Continuous F) :
    ∫ k : maxCompactU ε, F (fun _ : Unit ↦ k) * conj (weightMinors w k) ∂haarK ε =
      w.kTypeNormSq * F 1 := by
  let rot (θ : UnitAddCircle) : maxCompactU ε := diagTorusK fun i ↦ θ.toCircle ^ o i
  have norm_sq (k : maxCompactU ε) :
      ∫ θ, F (fun _ ↦ ↑(rot θ * k)) * conj (weightMinors w (rot θ * k).val) =
        (‖weightMinors w k.val‖ ^ 2 : ℝ) * F 1 := by
    have k_mem : (k.val : Matrix n n ℂ) ∈ blockDiagAlg ε := mem_maxCompactU.1 k.property
    have mean := hF.circle_mean_weightMinors ho (g := fun _ ↦ k) (hε := .inr rfl)
      (hu := fun _ ↦ hw) (hg := fun _ ↦ k_mem) (q := fun _ ↦ conj (weightMinors w k.val))
      (hq := analyticOnNhd_const)
    have twist (θ : UnitAddCircle) : conj (weightMinors w (rot θ * k).val) =
        (∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ w i)⁻¹ * conj (weightMinors w k.val) := by
      have val : ((rot θ * k).val : Matrix n n ℂ)
          = diagonal (fun i ↦ (θ.toCircle : ℂ) ^ o i) * k.val := by
        have e : ((rot θ).val : Matrix n n ℂ) = diagonal fun i ↦ (θ.toCircle : ℂ) ^ o i :=
          congrArg diagonal (funext fun i ↦ by simp)
        rw [← e]
        rfl
      have ne (i : n) : (θ.toCircle : ℂ) ^ o i ≠ 0 := zpow_ne_zero _ (Circle.coe_ne_zero _)
      have unit (i : n) : conj ((θ.toCircle : ℂ) ^ o i) = ((θ.toCircle : ℂ) ^ o i)⁻¹ := by
        rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow]
      rw [val, weightMinors_diagonal_mul (GeneralLinearGroup.det_ne_zero _) ne, map_mul, map_prod,
        ← prod_inv_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)
      rw [map_zpow₀, unit, inv_zpow]
    have swap (θ : UnitAddCircle) : (fun _ : Unit ↦ ↑(rot θ * k))
        = fun _ : Unit ↦ diagTorus ε (fun i ↦ θ.toCircle ^ o i) * (k : USign ε) := rfl
    simp only [twist, swap]
    rw [mean, Fintype.prod_unique, ofReal_pow, ← conj_mul']
  have rot_meas : Measurable (Function.uncurry fun θ (k : maxCompactU ε) ↦ rot θ * k) :=
    Continuous.measurable (by fun_prop)
  have integrable : Integrable
      (fun k : maxCompactU ε ↦ F (fun _ : Unit ↦ k) * conj (weightMinors w k)) (haarK ε) :=
    integrable_of_compactSpace
      (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))
  rw [integral_eq_of_circle_mean (T := fun θ k ↦ rot θ * k) rot_meas
    (fun θ ↦ measurePreserving_mul_left _ (rot θ)) integrable norm_sq]
  rw [integral_mul_const, integral_complex_ofReal]
  rfl

end New
