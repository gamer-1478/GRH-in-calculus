import Lib.General.LinearAlgebra.MinorProducts

/-!
# Gram determinants as squared volumes

A Gram determinant is the squared volume of the box spanned by the family. A basis is completed one
independent edge at a time. Volumes scale by `|det C|²` under a change of edges `C`. A positive
semidefinite form `G = B* B` is the Euclidean form of the vectors `B v`; Hadamard's inequality is
`λ ≤ e^{λ-1}` for the eigenvalues of the normalised box, and Cauchy–Schwarz for two boxes is
Cauchy–Binet: a sum over coordinate projections.
-/

open Module Submodule Real LinearMap Matrix Fintype NormedField InnerProductSpace

open scoped ComplexOrder

namespace New

section Basis

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- An independent family is completed to a basis by members of a spanning set: keep the longest
independent extension. -/
lemma exists_extend_basis_of_span_eq_top {n : ℕ} {S : Set V} {y : Fin n → V}
    (hy : LinearIndependent ℂ y) (hS : span ℂ S = ⊤) :
    ∃ (n' : ℕ) (z : Fin n' → V),
      (∀ i : Fin n', z i ∈ S) ∧
      LinearIndependent ℂ (Sum.elim y z) ∧
      finrank ℂ V = n + n' := by
  classical
  let P : ℕ → Prop := fun m ↦
    ∃ z : Fin m → V, (∀ i, z i ∈ S) ∧ LinearIndependent ℂ (Fin.append y z)
  have P_zero : P 0 := by
    refine ⟨Fin.elim0, fun i ↦ i.elim0, ?_⟩
    rw [Fin.append_elim0]
    exact hy.comp _ (Fin.cast_injective _)
  have P_bound : ∀ m, P m → m ≤ finrank ℂ V := by
    rintro m ⟨z, -, h⟩
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨z, hz, hli⟩ : P (Nat.findGreatest P (finrank ℂ V)) :=
    Nat.findGreatest_spec (Nat.zero_le _) P_zero
  have spans : span ℂ (Set.range (Fin.append y z)) = ⊤ := by
    by_contra hne
    obtain ⟨s, hs, hout⟩ : ∃ s ∈ S, s ∉ span ℂ (Set.range (Fin.append y z)) := by
      by_contra! h
      exact hne (top_le_iff.1 (hS ▸ span_le.2 h))
    have longer : P (Nat.findGreatest P (finrank ℂ V) + 1) := by
      refine ⟨Fin.snoc z s, Fin.lastCases (by simpa using hs) fun i ↦ by simpa using hz i, ?_⟩
      rw [Fin.append_right_snoc]
      exact linearIndependent_finSnoc.2 ⟨hli, hout⟩
    have := Nat.le_findGreatest (P_bound _ longer) longer
    omega
  refine ⟨_, z, hz, ?_, ?_⟩
  · have h : Sum.elim y z = Fin.append y z ∘ finSumFinEquiv := by
      funext i
      rcases i with i | i <;> simp
    rw [h]
    exact hli.comp _ finSumFinEquiv.injective
  · rw [finrank_eq_card_basis (Module.Basis.mk hli spans.ge), Fintype.card_fin]

end Basis

section Gram

variable {W H S : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Module.Finite ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype S] [DecidableEq S]

/-- The inner products of two families of combinations of the edges `f`. -/
lemma gram_sum_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (f : S → E)
    (A B : Matrix S S ℂ) :
    (of fun a b ↦ ⟪∑ c, A c a • f c, ∑ c, B c b • f c⟫_ℂ) = Aᴴ * gram ℂ f * B := by
  ext a b
  simp only [of_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Matrix.mul_apply,
    conjTranspose_apply, gram_apply, Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  first
    | exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
    | (rw [Finset.sum_comm]
       exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring)

/-- A linear map multiplies all squared volumes of full dimension by the same factor. -/
lemma det_gram_comp (u : W →ₗ[ℂ] H) (x : S → W) (h_card : finrank ℂ W = card S) :
    (gram ℂ (u ∘ x)).det = u.normDet ^ 2 * (gram ℂ x).det := by
  -- express the edges `x` in an orthonormal box `e`; both volumes pick up `|det C|²`
  let e : OrthonormalBasis S ℂ W :=
    (stdOrthonormalBasis ℂ W).reindex (Fintype.equivOfCardEq (by simp [h_card]))
  let C : Matrix S S ℂ := of fun i k ↦ ⟪e i, x k⟫_ℂ
  have hx : ∀ k, x k = ∑ i, C i k • e i := fun k ↦ (e.sum_repr' (x k)).symm
  have change : gram ℂ x = Cᴴ * gram ℂ e * C := by
    rw [← gram_sum_smul]
    ext a b
    simp only [gram_apply, of_apply, ← hx]
  have hux : ∀ k, u (x k) = ∑ i, C i k • u (e i) := fun k ↦ by
    conv_lhs => rw [hx k]
    simp
  have changeu : gram ℂ (u ∘ x) = Cᴴ * gram ℂ (u ∘ e) * C := by
    rw [← gram_sum_smul]
    ext a b
    simp only [gram_apply, of_apply, Function.comp_apply, ← hux]
  have unit : gram ℂ e = 1 := gram_eq_one_iff_orthonormal.2 e.orthonormal
  have hu : (gram ℂ (u ∘ e)).det = u.normDet ^ 2 := by
    simpa using (u.normDet_sq_eq_det_gram e).symm
  rw [changeu, change, unit, Matrix.mul_one]
  simp only [det_mul, hu]
  ring

/-- Ultrametric Leibniz bound. -/
lemma norm_det_le_one_of_entries {F : Type*} [NormedField F] [IsUltrametricDist F]
    {M : Matrix S S F} (hM : ∀ a b, ‖M a b‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ ↦ ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.prod_le_one (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hM _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Integral inner products bound the squared volume times the two changes of edges. -/
lemma norm_det_mul_det_gram_mul_det_le_one {F : Type} [NormedField F] [IsUltrametricDist F]
    (ι : ℂ →+* F) {φ : S → H} {u u' : Matrix S S ℂ}
    (h_inner : ∀ a b : S, ‖ι ⟪∑ c : S, u' a c • φ c, ∑ c : S, u b c • φ c⟫_ℂ‖ ≤ 1) :
    ‖ι (starRingEnd ℂ u'.det)‖ * ‖ι (gram ℂ φ).det‖ * ‖ι u.det‖ ≤ 1 := by
  set M : Matrix S S ℂ :=
    of fun a b ↦ ⟪∑ c, u'ᵀ c a • φ c, ∑ c, uᵀ c b • φ c⟫_ℂ with hM
  have hdet : M.det = starRingEnd ℂ u'.det * (gram ℂ φ).det * u.det := by
    rw [hM, gram_sum_smul, det_mul, det_mul, det_conjTranspose, det_transpose, det_transpose,
      starRingEnd_apply]
  have h_int : ‖ι M.det‖ ≤ 1 := by
    rw [ι.map_det]
    exact norm_det_le_one_of_entries fun a b ↦ h_inner a b
  rwa [hdet, map_mul, map_mul, norm_mul, norm_mul] at h_int

end Gram

section Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Hadamard: a box is no larger than the product of its edge lengths. -/
lemma norm_det_gram_le_prod {m : ℕ} (w : Fin m → E) :
    ‖(gram ℂ w).det‖ ≤ ∏ i, ‖w i‖ ^ 2 := by
  by_cases h : ∃ i, w i = 0
  · obtain ⟨i, hi⟩ := h
    rw [det_eq_zero_of_row_eq_zero i fun j ↦ by simp [gram_apply, hi], norm_zero]
    exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  push Not at h
  have hr : ∀ i, ‖w i‖ ≠ 0 := fun i ↦ norm_ne_zero_iff.2 (h i)
  let u : Fin m → E := fun i ↦ ((‖w i‖ : ℂ))⁻¹ • w i
  let D : Matrix (Fin m) (Fin m) ℂ := diagonal fun i ↦ (‖w i‖ : ℂ)
  have split : gram ℂ w = D * gram ℂ u * D := by
    ext a b
    have ha : (‖w a‖ : ℂ) ≠ 0 := by exact_mod_cast hr a
    have hb : (‖w b‖ : ℂ) ≠ 0 := by exact_mod_cast hr b
    simp only [D, u, mul_diagonal, diagonal_mul, gram_apply, inner_smul_left, inner_smul_right,
      map_inv₀, Complex.conj_ofReal]
    field_simp
  have unit : ∀ i, ‖u i‖ = 1 := fun i ↦ by
    simp [u, norm_smul, hr i]
  have hpsd : (gram ℂ u).PosSemidef := posSemidef_gram ℂ u
  set lam := hpsd.1.eigenvalues with hlam
  have trace_eq : ∑ i, lam i = m := by
    have h1 : (gram ℂ u).trace = (m : ℂ) := by
      simp [Matrix.trace, gram_apply, inner_self_eq_norm_sq_to_K, unit]
    rw [hpsd.1.trace_eq_sum_eigenvalues] at h1
    exact_mod_cast h1
  have prod_le : ∏ i, lam i ≤ 1 := by
    calc ∏ i, lam i ≤ ∏ i, Real.exp (lam i - 1) :=
          Finset.prod_le_prod (fun i _ ↦ hpsd.eigenvalues_nonneg i) fun i _ ↦ by
            simpa using Real.add_one_le_exp (lam i - 1)
      _ = 1 := by
          rw [← Real.exp_sum, Finset.sum_sub_distrib, trace_eq]
          simp
  have det_u : ‖(gram ℂ u).det‖ ≤ 1 := by
    rw [hpsd.1.det_eq_prod_eigenvalues, norm_prod]
    refine le_of_eq_of_le (Finset.prod_congr rfl fun i _ ↦ ?_) prod_le
    exact Complex.norm_of_nonneg (hpsd.eigenvalues_nonneg i)
  have det_D : ‖D.det‖ = ∏ i, ‖w i‖ := by
    simp [D, det_diagonal, norm_prod]
  rw [split, det_mul, det_mul, norm_mul, norm_mul, det_D, Finset.prod_pow, sq]
  have nonneg : 0 ≤ ∏ i, ‖w i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right nonneg det_u) nonneg

end Volume

section FormGram

variable {I S : Type} [Fintype I] {G : Matrix I I ℂ}

/-- The matrix of the products `star (v i) ⬝ᵥ G *ᵥ v k` of a family `v` for the form `G`. -/
noncomputable def formGram (G : Matrix I I ℂ) (v : S → I → ℂ) : Matrix S S ℂ :=
  of fun i k ↦ star (v i) ⬝ᵥ G *ᵥ v k

/-- A semidefinite form is a sum of squares. -/
lemma exists_sqrt_form (hG : G.PosSemidef) : ∃ B : Matrix I I ℂ, G = Bᴴ * B := by
  classical
  open scoped MatrixOrder Matrix.Norms.L2Operator in
  obtain ⟨B, hB⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hG)
  exact ⟨B, hB⟩

/-- In the coordinates `B v`, the form is the Euclidean inner product. -/
lemma formGram_eq_gram (B : Matrix I I ℂ) (v : S → I → ℂ) :
    formGram (Bᴴ * B) v = gram ℂ fun i ↦ WithLp.toLp 2 (B *ᵥ v i) := by
  ext i k
  simp only [formGram, of_apply, gram_apply, EuclideanSpace.inner_toLp_toLp]
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct_comm]

/-- The matrix `formGram G v` of a positive semidefinite form is positive semidefinite. -/
lemma posSemidef_formGram [Fintype S] (hG : G.PosSemidef) (v : S → I → ℂ) :
    (formGram G v).PosSemidef := by
  obtain ⟨B, rfl⟩ := exists_sqrt_form hG
  rw [formGram_eq_gram]
  exact posSemidef_gram ℂ _

/-- Hadamard for a form: `n` edges of squared length `≤ e^h` span squared volume `≤ e^{nh}`. -/
lemma norm_det_formGram_le (hG : G.PosSemidef) {n : ℕ} {v : Fin n → I → ℂ} {h : ℝ}
    (hv : ∀ i : Fin n, (star (v i) ⬝ᵥ G *ᵥ v i).re ≤ exp h) :
    ‖(formGram G v).det‖ ≤ exp (n * h) := by
  obtain ⟨B, rfl⟩ := exists_sqrt_form hG
  have edge : ∀ i, ‖WithLp.toLp 2 (B *ᵥ v i)‖ ^ 2 ≤ exp h := by
    intro i
    have h1 : formGram (Bᴴ * B) v i i = (‖WithLp.toLp 2 (B *ᵥ v i)‖ : ℂ) ^ 2 := by
      rw [formGram_eq_gram, gram_apply]
      exact inner_self_eq_norm_sq_to_K _
    have h2 : (star (v i) ⬝ᵥ (Bᴴ * B) *ᵥ v i).re = ‖WithLp.toLp 2 (B *ᵥ v i)‖ ^ 2 := by
      change (formGram (Bᴴ * B) v i i).re = _
      rw [h1, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact h2 ▸ hv i
  rw [formGram_eq_gram]
  refine (norm_det_gram_le_prod _).trans ?_
  calc ∏ i, ‖WithLp.toLp 2 (B *ᵥ v i)‖ ^ 2 ≤ ∏ _i : Fin n, exp h :=
        Finset.prod_le_prod (fun _ _ ↦ sq_nonneg _) fun i _ ↦ edge i
    _ = exp (n * h) := by rw [Fin.prod_const, exp_nat_mul]

/-- Cauchy–Schwarz for two boxes: by Cauchy–Binet each determinant is a sum over the coordinate
projections of the products of the projected volumes. -/
lemma norm_det_pairing_sq_le [Fintype S] [DecidableEq S] (hG : G.PosSemidef) (v w : S → I → ℂ) :
    ‖(of fun i k : S ↦ star (v i) ⬝ᵥ G *ᵥ w k).det‖ ^ 2 ≤
      ‖(formGram G v).det‖ * ‖(formGram G w).det‖ := by
  obtain ⟨B, rfl⟩ := exists_sqrt_form hG
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let f : Fin (card S) ≃ S := (Fintype.equivFin S).symm
  let M : (S → I → ℂ) → Matrix I (Fin (card S)) ℂ := fun x ↦ of fun i a ↦ (B *ᵥ x (f a)) i
  have pair : ∀ x y : S → I → ℂ,
      (of fun i k : S ↦ star (x i) ⬝ᵥ (Bᴴ * B) *ᵥ y k).det = ((M x)ᴴ * M y).det := by
    intro x y
    rw [← det_submatrix_equiv_self f]
    congr 1
    ext a b
    change star (x (f a)) ⬝ᵥ (Bᴴ * B) *ᵥ y (f b) = star (B *ᵥ x (f a)) ⬝ᵥ (B *ᵥ y (f b))
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  let p : (S → I → ℂ) → Set.powersetCard I (card S) → ℂ :=
    fun x T ↦ ((M x).submatrix (enumSubset T) id).det
  have binet : ∀ x y : S → I → ℂ, ((M x)ᴴ * M y).det = ∑ T, p y T * star (p x T) := by
    intro x y
    rw [det_mul_eq_sum_minors]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← conjTranspose_submatrix, det_conjTranspose]
  have self : ∀ x : S → I → ℂ, ‖(formGram (Bᴴ * B) x).det‖ = ∑ T, ‖p x T‖ ^ 2 := by
    intro x
    have h : (formGram (Bᴴ * B) x).det = ((∑ T, ‖p x T‖ ^ 2 : ℝ) : ℂ) := by
      change (of fun i k : S ↦ star (x i) ⬝ᵥ (Bᴴ * B) *ᵥ x k).det = _
      rw [pair, binet]
      push_cast
      exact Finset.sum_congr rfl fun T _ ↦ Complex.mul_conj' _
    rw [h, Complex.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [pair, binet, self v, self w]
  have tri : ‖∑ T, p w T * star (p v T)‖ ≤ ∑ T, ‖p v T‖ * ‖p w T‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun T _ ↦ by
      rw [norm_mul, norm_star, mul_comm])
  exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

end FormGram

end New
