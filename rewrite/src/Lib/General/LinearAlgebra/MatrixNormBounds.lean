import Lib.GLn.SchurModule.GramMatrix

/-!
# Auerbach bases, ultrametric matrix bounds and Gram norms

Auerbach's lemma is the choice of the `dim U` forms spanning the largest box: Cramer's rule then
bounds every other form. The Gram norm of the Weyl modules is the Euclidean norm of `B ξ` where
`G = B* B`, so its triangle inequality and duality are those of `ℂⁿ`.
-/

/-! ## Auerbach's lemma for a compact family of linear forms -/

section Auerbach

open Module Matrix

/-- Auerbach: maximise `‖φ det (ℓ (S k) (b j))‖` over `S`. -/
lemma New.exists_auerbach {K U A L ι : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [Fintype ι] {topA : TopologicalSpace A} [CompactSpace A] [NormedField L]
    (b : Basis ι K U) (ℓ : A → Dual K U) (h_sep : ∀ v : U, (∀ a : A, ℓ a v = 0) → v = 0)
    (φ : K →+* L) (hℓ_cont : ∀ v : U, Continuous fun a : A ↦ φ (ℓ a v)) :
    ∃ (S : ι → A) (z : Basis ι K U),
      (∀ k : ι, z.coord k = ℓ (S k)) ∧ ∀ (a : A) (k : ι), ‖φ (ℓ a (z k))‖ ≤ 1 := by
  classical
  let row : A → ι → K := fun a j ↦ ℓ a (b j)
  have expand : ∀ (a : A) (v : U), ℓ a v = row a ⬝ᵥ b.equivFun v := by
    intro a v
    conv_lhs => rw [← b.sum_equivFun v]
    simp only [map_sum, map_smul, smul_eq_mul, dotProduct, row, mul_comm]
  have rows_span : Submodule.span K (Set.range row) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let c : ι → K := fun j ↦ f fun i ↦ if j = i then 1 else 0
    have kill : ∀ a, ℓ a (∑ j, c j • b j) = 0 := by
      intro a
      have h0 : f (row a) = 0 := hf (Submodule.subset_span ⟨a, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ f (row a)] at h0
      simpa [row, c, mul_comm] using h0
    have hc : ∀ j, c j = 0 :=
      Fintype.linearIndependent_iff.1 b.linearIndependent c (h_sep _ kill)
    refine hf0 (LinearMap.ext fun x ↦ ?_)
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [show (f fun i ↦ if j = i then 1 else 0) = 0 from hc j,
      smul_zero]
  let N : (ι → A) → Matrix ι ι K := fun S ↦ of fun k j ↦ row (S k) j
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ι → A, (N S₀).det ≠ 0 := by
    obtain ⟨t, hts, htspan, hli⟩ := exists_linearIndependent K (Set.range row)
    let bt : Basis t K (ι → K) := Basis.mk hli (by rw [Subtype.range_coe, htspan, rows_span])
    let e : ι ≃ t := (Pi.basisFun K ι).indexEquiv bt
    choose S₀ hS₀ using fun k ↦ hts (e k).2
    refine ⟨S₀, ?_⟩
    have indep : LinearIndependent K (N S₀).row := by
      have h : (N S₀).row = fun k ↦ (e k : ι → K) := funext fun k ↦ hS₀ k
      rw [h]
      exact hli.comp e e.injective
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 indep)).ne_zero
  have map_det : ∀ S, φ (N S).det = (of fun k j ↦ φ (ℓ (S k) (b j))).det := fun S ↦ by
    rw [φ.map_det]
    rfl
  have cont : Continuous fun S : ι → A ↦ ‖φ (N S).det‖ := by
    simp only [map_det]
    exact (continuous_matrix fun k j ↦
      (hℓ_cont (b j)).comp (continuous_apply k)).matrix_det.norm
  obtain ⟨S, -, hS⟩ := isCompact_univ.exists_isMaxOn ⟨S₀, Set.mem_univ _⟩ cont.continuousOn
  have pos : 0 < ‖φ (N S).det‖ :=
    lt_of_lt_of_le (norm_pos_iff.2 ((map_ne_zero φ).2 hS₀)) (hS (Set.mem_univ S₀))
  have det_ne : (N S).det ≠ 0 := (map_ne_zero φ).1 (norm_pos_iff.1 pos)
  have : Invertible (N S) := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 det_ne)
  -- `z` is the basis in which the coordinates are the chosen forms
  let z : Basis ι K U := Basis.ofEquivFun (b.equivFun.trans (toLinearEquiv' (N S) this))
  have value : ∀ (v : U) (k : ι), (N S *ᵥ b.equivFun v) k = ℓ (S k) v :=
    fun v k ↦ (expand (S k) v).symm
  have hcoord : ∀ k, z.coord k = ℓ (S k) := by
    intro k
    refine LinearMap.ext fun v ↦ ?_
    rw [← value v k, Basis.coord_apply, Basis.ofEquivFun_repr_apply]
    rfl
  refine ⟨S, z, hcoord, fun a k ↦ ?_⟩
  set u : ι → K := row a ᵥ* (N S)⁻¹ with hu
  have row_eq : u ᵥ* N S = row a := by
    rw [hu, vecMul_vecMul, inv_mul_of_invertible, vecMul_one]
  have at_basis : N S *ᵥ b.equivFun (z k) = Pi.single k 1 := by
    funext m
    rw [value, ← hcoord, Basis.coord_apply, z.repr_self, Finsupp.single_eq_pi_single]
  have value_a : ℓ a (z k) = u k := by
    rw [expand, ← row_eq, ← dotProduct_mulVec, at_basis, dotProduct_single, mul_one]
  have cramer : (N (Function.update S k a)).det = u k * (N S).det := by
    have h1 : N (Function.update S k a) = (N S).updateRow k (∑ c, u c • N S c) := by
      have h2 : (∑ c, u c • N S c) = row a := by
        rw [← row_eq]
        funext j
        simp [vecMul, dotProduct]
      rw [h2]
      ext m j
      rw [updateRow_apply]
      by_cases hm : m = k
      · subst hm
        simp [N]
      · simp [N, hm]
    rw [h1, det_updateRow_sum, smul_eq_mul]
  have bound : ‖φ (u k)‖ * ‖φ (N S).det‖ ≤ ‖φ (N S).det‖ := by
    rw [← norm_mul, ← map_mul, ← cramer]
    exact hS (Set.mem_univ _)
  rw [value_a]
  exact (mul_le_iff_le_one_left pos).1 bound

end Auerbach

/-! ## Sup norm bound for matrix–vector products over ultrametric fields -/

/-- Over an ultrametric field, a matrix with entries of norm `≤ c` stretches by at most `c`. -/
lemma New.norm_mulVec_le_of_nonneg {K l m : Type*} [NormedField K] [IsUltrametricDist K]
    [Fintype l] [Fintype m] {M : Matrix l m K} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ (i : l) (j : m), ‖M i j‖ ≤ c) (x : m → K) :
    ‖M.mulVec x‖ ≤ c * ‖x‖ := by
  have hb : 0 ≤ c * ‖x‖ := mul_nonneg hc (norm_nonneg x)
  rw [pi_norm_le_iff_of_nonneg hb]
  intro i
  change ‖∑ j, M i j * x j‖ ≤ c * ‖x‖
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb fun j _ ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (hM i j) (norm_le_pi_norm x j) (norm_nonneg _) hc

/-- The form of `New.norm_mulVec_le_of_nonneg` for explicit constants. -/
lemma New.norm_mulVec_le {K l m : Type*} [NormedField K] [IsUltrametricDist K] [Fintype l]
    [Fintype m] {M : Matrix l m K} {c : ℝ} (hM : ∀ (i : l) (j : m), ‖M i j‖ ≤ c) (x : m → K)
    (hc : 0 ≤ c := by simp) :
    ‖M.mulVec x‖ ≤ c * ‖x‖ :=
  New.norm_mulVec_le_of_nonneg hc hM x

/-! ## Gram norms as Euclidean norms -/

namespace New

open Matrix «GL» InnerProductSpace

variable {T n : Type} [Fintype T] [DecidableEq T] [Fintype n] [DecidableEq n] {κ : T → ℕ → ℕ}
  (σ : ℂ ≃+* ℂ)

/-- Euclidean coordinates for the Gram norm: `√(ξ* G ξ) = ‖B ξ‖`. -/
lemma exists_sqrt_weylNormSq : ∃ B : Matrix (WeylIndex n κ) (WeylIndex n κ) ℂ,
    ∀ ξ : WeylIndex n κ → ℂ, √(weylNormSq ξ) = ‖WithLp.toLp 2 (B *ᵥ ξ)‖ := by
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1
    (Matrix.nonneg_iff_posSemidef.2
      (weylGramOver_posDef.posSemidef :
        (weylGramOver : Matrix (WeylIndex n κ) (WeylIndex n κ) ℂ).PosSemidef))
  refine ⟨B, fun ξ ↦ ?_⟩
  have h : (weylNormSq ξ : ℂ) = (‖WithLp.toLp 2 (B *ᵥ ξ)‖ : ℂ) ^ 2 := by
    have inner_eq : inner ℂ (WithLp.toLp 2 (B *ᵥ ξ)) (WithLp.toLp 2 (B *ᵥ ξ))
        = (‖WithLp.toLp 2 (B *ᵥ ξ)‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
    rw [← inner_eq, coe_weylNormSq, hB, star_eq_conjTranspose, EuclideanSpace.inner_toLp_toLp,
      ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct_comm]
  have h' : weylNormSq ξ = ‖WithLp.toLp 2 (B *ᵥ ξ)‖ ^ 2 := by exact_mod_cast h
  rw [h', Real.sqrt_sq (norm_nonneg _)]

/-- Duality: test against the unit vector in the direction of `σ ∘ v`. -/
lemma sqrt_weylNormSq_le_of_dual {v : WeylIndex n κ → ℂ} {C : ℝ}
    (h_dual : ∀ c : WeylIndex n κ → ℂ,
      (∀ w : WeylIndex n κ → ℂ, ‖σ (c ⬝ᵥ w)‖ ≤ √(weylNormSq (σ ∘ w))) → ‖σ (c ⬝ᵥ v)‖ ≤ C) :
    √(weylNormSq (σ ∘ v)) ≤ C := by
  obtain ⟨B, hB⟩ := exists_sqrt_weylNormSq (n := n) (κ := κ)
  set y := WithLp.toLp 2 (B *ᵥ (σ ∘ v)) with hy
  rw [hB, ← hy]
  by_cases h0 : ‖y‖ = 0
  · have h := h_dual 0 fun w ↦ by simp
    rw [h0]
    simpa using h
  let d : WeylIndex n κ → ℂ := (‖y‖ : ℂ)⁻¹ • (star (B *ᵥ (σ ∘ v)) ᵥ* B)
  let c : WeylIndex n κ → ℂ := σ.symm ∘ d
  have value : ∀ w : WeylIndex n κ → ℂ,
      σ (c ⬝ᵥ w) = (‖y‖ : ℂ)⁻¹ * inner ℂ y (WithLp.toLp 2 (B *ᵥ (σ ∘ w))) := by
    intro w
    have pull : σ (c ⬝ᵥ w) = d ⬝ᵥ (σ ∘ w) := by
      simp [c, dotProduct, map_sum, map_mul]
    rw [pull, hy, EuclideanSpace.inner_toLp_toLp, smul_dotProduct, smul_eq_mul,
      ← dotProduct_mulVec, dotProduct_comm (star _)]
  have norm_value : ∀ w : WeylIndex n κ → ℂ, ‖σ (c ⬝ᵥ w)‖ ≤ √(weylNormSq (σ ∘ w)) := by
    intro w
    rw [value, hB, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_eq_div,
      div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)), mul_comm]
    exact norm_inner_le_norm _ _
  have self : σ (c ⬝ᵥ v) = (‖y‖ : ℂ) := by
    have h0' : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast h0
    have inner_eq : inner ℂ y y = (‖y‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
    rw [value, ← hy, inner_eq]
    field_simp
  have h := h_dual c norm_value
  rwa [self, Complex.norm_real, norm_norm] at h

/-- The triangle inequality of `ℂⁿ` in the coordinates `B (σ ∘ ξ)`. -/
lemma sqrt_weylNormSq_sum_le {α : Type*} (s : Finset α) (f : α → WeylIndex n κ → ℂ) :
    √(weylNormSq (σ ∘ ∑ a ∈ s, f a)) ≤ ∑ a ∈ s, √(weylNormSq (σ ∘ f a)) := by
  obtain ⟨B, hB⟩ := exists_sqrt_weylNormSq (n := n) (κ := κ)
  have add : σ ∘ (∑ a ∈ s, f a) = ∑ a ∈ s, σ ∘ f a := by
    funext i
    simp [Finset.sum_apply, map_sum]
  simp only [hB]
  rw [add, mulVec_sum, WithLp.toLp_sum]
  exact norm_sum_le _ _

end New
