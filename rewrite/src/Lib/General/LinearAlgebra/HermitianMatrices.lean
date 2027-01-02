import Lib.General.Analysis.GaussianIntegral
import Lib.General.Groups.CongruenceSubgroups

/-!
# Determinants of hermitian forms, principal minors and hermitian involutions

A positive semidefinite matrix is studied through its quadratic form `v ↦ v* H v`: the largest value
on the unit sphere bounds every eigenvalue and hence the determinant (volume). Cauchy–Schwarz for
determinants is "the height of `(x, v)` is smallest at `x = -P⁻¹ A v`". Cholesky factorisation is
completing the square. Principal minors are determinants of matrices whose other rows are replaced
by rows of the identity.
-/

/-! ## Positive semidefinite matrices -/

section PosSemidefDet

open Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}

/-- The quadratic form of `Mᴴ A M` at `v` is the form of `A` at `M v`. -/
lemma New.star_dotProduct_conj_mulVec {a b : Type*} [Fintype a] [Fintype b] (M : Matrix a b ℂ)
    (A : Matrix a a ℂ) (v : b → ℂ) :
    star v ⬝ᵥ (Mᴴ * A * M) *ᵥ v = star (M *ᵥ v) ⬝ᵥ A *ᵥ (M *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]

/-- If `v* H v ≤ c |v|²` then `|det H| ≤ c ^ dim`: every eigenvalue is a value on the sphere. -/
lemma New.norm_det_le_pow_of_form_le {H : Matrix ι ι ℂ} (hH : H.PosSemidef) {c : ℝ}
    (hc : ∀ v : ι → ℂ, (star v ⬝ᵥ H *ᵥ v).re ≤ c * (star v ⬝ᵥ v).re) :
    ‖H.det‖ ≤ c ^ Fintype.card ι := by
  have le : ∀ i, hH.1.eigenvalues i ≤ c := by
    intro i
    have unit : star ⇑(hH.1.eigenvectorBasis i) ⬝ᵥ ⇑(hH.1.eigenvectorBasis i) = (1 : ℂ) := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hH.1.eigenvectorBasis.orthonormal.1 i]
      simp
    have h := hc ⇑(hH.1.eigenvectorBasis i)
    rw [unit, Complex.one_re, mul_one] at h
    exact (hH.1.eigenvalues_eq i).le.trans h
  rw [hH.1.det_eq_prod_eigenvalues, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  exact (Complex.norm_of_nonneg (hH.eigenvalues_nonneg i)).le.trans (le i)

/-- `0 ≤ P ≤ Q` implies `|det P| ≤ |det Q|`: in coordinates where `Q` is the unit form, `P` takes
values at most `1` on the unit sphere. -/
lemma New.norm_det_le_norm_det_of_posSemidef (hP : P.PosSemidef) (h_le : (Q - P).PosSemidef) :
    ‖P.det‖ ≤ ‖Q.det‖ := by
  have mono : ∀ v : ι → ℂ, star v ⬝ᵥ P *ᵥ v ≤ star v ⬝ᵥ Q *ᵥ v := by
    intro v
    have h := h_le.dotProduct_mulVec_nonneg v
    rwa [sub_mulVec, dotProduct_sub, sub_nonneg] at h
  by_cases hQ : Q.det = 0
  · obtain ⟨v, hv, hQv⟩ := exists_mulVec_eq_zero_iff.2 hQ
    have h0 : star v ⬝ᵥ P *ᵥ v = 0 := by
      refine le_antisymm ?_ (hP.dotProduct_mulVec_nonneg v)
      simpa [hQv] using mono v
    have hPv := hP.dotProduct_mulVec_zero_iff.1 h0
    rw [exists_mulVec_eq_zero_iff.1 ⟨v, hv, hPv⟩]
    simp
  have hQpsd : Q.PosSemidef := by
    have h := h_le.add hP
    rwa [sub_add_cancel] at h
  obtain ⟨R, hR⟩ : ∃ R : Matrix ι ι ℂ, Q = Rᴴ * R := by
    open scoped MatrixOrder Matrix.Norms.L2Operator in
    obtain ⟨R, hR⟩ :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (Matrix.nonneg_iff_posSemidef.2 hQpsd)
    exact ⟨R, hR⟩
  have hRdet : IsUnit R.det := by
    refine isUnit_iff_ne_zero.2 fun h ↦ hQ ?_
    rw [hR, det_mul, h, mul_zero]
  set H : Matrix ι ι ℂ := (R⁻¹)ᴴ * P * R⁻¹ with hH
  have hHpsd : H.PosSemidef := hP.conjTranspose_mul_mul_same _
  have back : Rᴴ * H * R = P := by
    have h1 : R⁻¹ * R = 1 := nonsing_inv_mul _ hRdet
    have h2 : Rᴴ * (R⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
    calc Rᴴ * H * R = (Rᴴ * (R⁻¹)ᴴ) * P * (R⁻¹ * R) := by rw [hH]; simp only [Matrix.mul_assoc]
      _ = P := by rw [h2, h1, Matrix.one_mul, Matrix.mul_one]
  have detH : ‖H.det‖ ≤ 1 := by
    refine (New.norm_det_le_pow_of_form_le hHpsd (c := 1) fun v ↦ ?_).trans_eq (one_pow _)
    have image : R *ᵥ (R⁻¹ *ᵥ v) = v := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hRdet, one_mulVec]
    have h := mono (R⁻¹ *ᵥ v)
    have hQform : star (R⁻¹ *ᵥ v) ⬝ᵥ Q *ᵥ (R⁻¹ *ᵥ v) = star v ⬝ᵥ v := by
      have e : Q = Rᴴ * 1 * R := by rw [Matrix.mul_one, hR]
      rw [e, New.star_dotProduct_conj_mulVec, image, one_mulVec]
    rw [one_mul, hH, New.star_dotProduct_conj_mulVec, ← hQform]
    exact (Complex.le_def.1 h).1
  have eP : ‖P.det‖ = ‖H.det‖ * ‖R.det‖ ^ 2 := by
    rw [← back, det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
    ring
  have eQ : ‖Q.det‖ = ‖R.det‖ ^ 2 := by
    rw [hR, det_mul, det_conjTranspose, norm_mul, norm_star, sq]
  rw [eP, eQ]
  exact mul_le_of_le_one_left (sq_nonneg _) detH

/-- Cauchy–Schwarz for determinants of a positive semidefinite block matrix. -/
lemma New.norm_det_sq_le_of_posSemidef {A B : Matrix ι ι ℂ} (h : (fromBlocks P A B Q).PosSemidef) :
    ‖A.det‖ ^ 2 ≤ ‖P.det‖ * ‖Q.det‖ := by
  obtain ⟨hPh, hAB, -, hQh⟩ := isHermitian_fromBlocks_iff.1 h.isHermitian
  have hP : P.PosSemidef := h.submatrix Sum.inl
  have form : ∀ x v : ι → ℂ, star (Sum.elim x v) ⬝ᵥ fromBlocks P A B Q *ᵥ Sum.elim x v
      = star x ⬝ᵥ (P *ᵥ x + A *ᵥ v) + star v ⬝ᵥ (B *ᵥ x + Q *ᵥ v) := by
    intro x v
    have hs : star (Sum.elim x v) = Sum.elim (star x) (star v) := by
      funext i
      rcases i with i | i <;> rfl
    rw [hs, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      sumElim_dotProduct_sumElim]
  by_cases hPdet : P.det = 0
  · -- a flat direction `x` of `P` is flat for the whole block, so `Aᴴ x = 0`
    obtain ⟨x, hx, hPx⟩ := exists_mulVec_eq_zero_iff.2 hPdet
    have h0 : star (Sum.elim x 0) ⬝ᵥ fromBlocks P A B Q *ᵥ Sum.elim x 0 = 0 := by
      rw [form]
      simp [hPx]
    have h1 := h.dotProduct_mulVec_zero_iff.1 h0
    have hBx : B *ᵥ x = 0 := by
      funext i
      have h2 := congrFun h1 (Sum.inr i)
      rw [fromBlocks_mulVec] at h2
      simpa using h2
    have hBdet : B.det = 0 := exists_mulVec_eq_zero_iff.1 ⟨x, hx, hBx⟩
    have hAdet : A.det = 0 := by
      have e : Bᴴ = A := by rw [← hAB, conjTranspose_conjTranspose]
      rw [← e, det_conjTranspose, hBdet, star_zero]
    simp [hAdet, hPdet]
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.2 hPdet
  have hPpos : P.PosDef := hP.posDef_iff_det_ne_zero.2 hPdet
  have hBA : B = Aᴴ := by rw [← hAB]
  set M : Matrix ι ι ℂ := Aᴴ * P⁻¹ * A with hM
  have hMpsd : M.PosSemidef := hPpos.inv.posSemidef.conjTranspose_mul_mul_same _
  have height : (Q - M).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hQh.sub hMpsd.1) fun v ↦ ?_
    have h1 := h.dotProduct_mulVec_nonneg (Sum.elim (-(P⁻¹ *ᵥ (A *ᵥ v))) v)
    have flat : P *ᵥ (-(P⁻¹ *ᵥ (A *ᵥ v))) + A *ᵥ v = 0 := by
      rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hPunit, one_mulVec, neg_add_cancel]
    have rest : B *ᵥ (-(P⁻¹ *ᵥ (A *ᵥ v))) + Q *ᵥ v = (Q - M) *ᵥ v := by
      rw [hM, ← hBA, sub_mulVec, mulVec_neg, neg_add_eq_sub]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rwa [form, flat, rest, dotProduct_zero, zero_add] at h1
  have le := New.norm_det_le_norm_det_of_posSemidef hMpsd height
  have value : ‖M.det‖ = ‖A.det‖ ^ 2 / ‖P.det‖ := by
    rw [hM, det_mul, det_mul, det_conjTranspose, det_nonsing_inv, Ring.inverse_eq_inv',
      norm_mul, norm_mul, norm_star, norm_inv]
    ring
  rw [value, div_le_iff₀ (norm_pos_iff.2 hPdet), mul_comm ‖Q.det‖] at le
  exact le

/-- Cholesky by completing the square: a lower triangular `Γ` with `Γᴴ G Γ = 1`. -/
lemma New.exists_lowerTriangular_conjTranspose_mul_mul_eq_one {m : ℕ}
    {G : Matrix (Fin m) (Fin m) ℂ} (hG : G.PosDef) :
    ∃ Γ : Matrix (Fin m) (Fin m) ℂ, (∀ a b : Fin m, a < b → Γ a b = 0) ∧ Γᴴ * G * Γ = 1 := by
  induction m with
  | zero => exact ⟨0, fun a ↦ a.elim0, by ext a; exact a.elim0⟩
  | succ m ih =>
    set G' : Matrix (Fin m) (Fin m) ℂ := G.submatrix Fin.succ Fin.succ with hG'
    obtain ⟨Γ', tri, orth⟩ := ih (hG.submatrix (Fin.succ_injective m))
    rw [← hG'] at orth
    have inv : G' * (Γ' * Γ'ᴴ) = 1 := by
      refine mul_eq_one_comm.1 ?_
      rw [Matrix.mul_assoc]
      exact mul_eq_one_comm.1 orth
    let r : Fin m → ℂ := fun i ↦ G i.succ 0
    let z : Fin m → ℂ := (Γ' * Γ'ᴴ) *ᵥ r
    let x : Fin (m + 1) → ℂ := Fin.cons 1 (-z)
    -- `x` is `G`-orthogonal to the last `m` coordinate directions
    have Gx : ∀ i : Fin m, (G *ᵥ x) i.succ = 0 := by
      intro i
      have h1 : (G' *ᵥ z) i = r i := by
        have : G' *ᵥ z = r := by rw [mulVec_mulVec, inv, one_mulVec]
        rw [this]
      have h2 : (G *ᵥ x) i.succ = r i - (G' *ᵥ z) i := by
        simp only [mulVec, dotProduct, Fin.sum_univ_succ, x, r, G', Fin.cons_zero, Fin.cons_succ,
          mul_one, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, submatrix_apply, sub_eq_add_neg]
      rw [h2, h1, sub_self]
    have x_ne : x ≠ 0 := fun h ↦ one_ne_zero (α := ℂ) (by simpa [x] using congrFun h 0)
    set q : ℂ := star x ⬝ᵥ G *ᵥ x with hq
    obtain ⟨qre, qim⟩ := Complex.pos_iff.1 (hG.dotProduct_mulVec_pos x_ne)
    let s : ℂ := ((√q.re)⁻¹ : ℝ)
    have scale : star s * (s * q) = 1 := by
      have hqr : q = (q.re : ℂ) := Complex.ext (by simp) (by simpa [hq] using qim.symm)
      have hs : star s = s := Complex.conj_ofReal _
      have hsq : √q.re * √q.re = q.re := Real.mul_self_sqrt (le_of_lt qre)
      have h0 : √q.re ≠ 0 := (Real.sqrt_pos.2 qre).ne'
      have key : (√q.re)⁻¹ * ((√q.re)⁻¹ * q.re) = 1 := by
        field_simp
        rw [sq, hsq]
      rw [hs, hqr]
      simp only [s, Complex.ofReal_re]
      exact_mod_cast key
    let Γ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      of fun a b ↦ Fin.cases (motive := fun _ ↦ ℂ) (s * x a)
        (fun b' ↦ (Fin.cons 0 (fun i ↦ Γ' i b') : Fin (m + 1) → ℂ) a) b
    have col0 : (fun i ↦ Γ i 0) = s • x := rfl
    have colS : ∀ b : Fin m, (fun i ↦ Γ i b.succ) = Fin.cons 0 (fun i ↦ Γ' i b) := fun _ ↦ rfl
    have entry : ∀ a b, (Γᴴ * G * Γ) a b = star (fun i ↦ Γ i a) ⬝ᵥ G *ᵥ (fun i ↦ Γ i b) := by
      intro a b
      rw [Matrix.mul_assoc]
      rfl
    have cross : ∀ a : Fin m, (Γᴴ * G * Γ) a.succ 0 = 0 := by
      intro a
      rw [entry, col0, colS, mulVec_smul]
      simp only [dotProduct, Fin.sum_univ_succ, Pi.star_apply, Pi.smul_apply, Fin.cons_zero,
        Fin.cons_succ, star_zero, zero_mul, zero_add, Gx, smul_zero, mul_zero,
        Finset.sum_const_zero]
    have herm : (Γᴴ * G * Γ).IsHermitian := isHermitian_conjTranspose_mul_mul _ hG.1
    refine ⟨Γ, fun a b hab ↦ ?_, ?_⟩
    · induction b using Fin.cases with
      | zero => exact absurd hab (Fin.not_lt_zero a)
      | succ b =>
        induction a using Fin.cases with
        | zero => rfl
        | succ a => exact tri a b (Fin.succ_lt_succ_iff.1 hab)
    · ext a b
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero =>
          rw [entry, col0, one_apply_eq, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
          simpa [smul_eq_mul, ← hq] using scale
        | succ b =>
          rw [← herm.apply, cross, star_zero, one_apply_ne (Fin.succ_ne_zero b).symm]
      | succ a =>
        induction b using Fin.cases with
        | zero => rw [cross, one_apply_ne (Fin.succ_ne_zero a)]
        | succ b =>
          have h : (Γᴴ * G * Γ) a.succ b.succ = (Γ'ᴴ * G' * Γ') a b := by
            rw [entry, colS, colS, Matrix.mul_assoc]
            change _ = star (fun i ↦ Γ' i a) ⬝ᵥ G' *ᵥ (fun i ↦ Γ' i b)
            simp only [dotProduct, mulVec, Fin.sum_univ_succ, Pi.star_apply, Fin.cons_zero,
              Fin.cons_succ, star_zero, zero_mul, zero_add, mul_zero, G', submatrix_apply]
          rw [h, orth]
          simp [one_apply, Fin.succ_inj]

end PosSemidefDet

/-! ## Principal minors -/

section PrincipalMinors

open Matrix ComplexOrder ComplexConjugate Fintype Norms.L2Operator

namespace New

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The principal minor of the complex matrix `y` on the set of indices satisfying `p`. -/
noncomputable def principalMinor (y : Matrix n n ℂ) (p : n → Prop) [DecidablePred p] : ℂ :=
  (toSquareBlockProp y p).det

variable {x b : Matrix n n ℂ} {p : n → Prop} [DecidablePred p] {ε : n → ℤˣ} (g : USign ε)

/-- A projected box is no larger than the `k`-th power of the largest stretching factor. -/
theorem norm_principalMinor_le_pow : ‖principalMinor x p‖ ≤ ‖x‖ ^ card {i // p i} := by
  set A : Matrix {i // p i} {i // p i} ℂ := toSquareBlockProp x p with hA
  have sq_re : ∀ {a : Type _} [Fintype a] (y : a → ℂ), (star y ⬝ᵥ y).re = ∑ i, ‖y i‖ ^ 2 := by
    intro a _ y
    simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
  have form : ∀ v : {i // p i} → ℂ,
      (star v ⬝ᵥ (Aᴴ * A) *ᵥ v).re ≤ ‖x‖ ^ 2 * (star v ⬝ᵥ v).re := by
    intro v
    let w : n → ℂ := fun i ↦ if h : p i then v ⟨i, h⟩ else 0
    have wval : ∀ i : {i // p i}, w i = v i := fun i ↦ dif_pos i.2
    have hw : ∑ i, ‖w i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
      rw [← Fintype.sum_subtype_add_sum_subtype p]
      have h0 : ∑ i : {i // ¬p i}, ‖w i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [w, i.2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [wval]
    have hAv : ∀ i : {i // p i}, (A *ᵥ v) i = (x *ᵥ w) i := by
      intro i
      simp only [mulVec, dotProduct]
      rw [← Fintype.sum_subtype_add_sum_subtype p (fun j ↦ x i j * w j)]
      have h0 : ∑ j : {j // ¬p j}, x i j * w j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [w, j.2]
      rw [h0, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [wval]; rfl
    have stretch : ∑ i, ‖(x *ᵥ w) i‖ ^ 2 ≤ ‖x‖ ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
      have h := l2_opNorm_mulVec x (WithLp.toLp 2 w)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
      exact h2
    have e : (star v ⬝ᵥ (Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    rw [e, sq_re, sq_re, ← hw]
    refine le_trans ?_ stretch
    rw [← Fintype.sum_subtype_add_sum_subtype p (fun i ↦ ‖(x *ᵥ w) i‖ ^ 2)]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hAv]
  have det := norm_det_le_pow_of_form_le (posSemidef_conjTranspose_mul_self A) form
  rw [det_mul, det_conjTranspose, norm_mul, norm_star, ← sq, ← pow_mul, mul_comm, pow_mul] at det
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) det

/-- Entries of the matrix with the rows of `x` on `p` and the rows of `1` off `p`. -/
lemma one_sub_diagonal_mul_apply (y : Matrix n n ℂ) (q : n → Prop) [DecidablePred q] (i j : n) :
    (1 - diagonal (fun i : n ↦ if q i then (1 : ℂ) else 0) * (1 - y)) i j
      = if q i then y i j else (1 : Matrix n n ℂ) i j := by
  rw [Matrix.sub_apply, diagonal_mul, Matrix.sub_apply]
  split_ifs <;> ring

/-- A principal minor is a full determinant. -/
@[local simp low]
theorem principalMinor_eq_det :
    principalMinor x p = (1 - diagonal (fun i : n ↦ if p i then 1 else 0) * (1 - x)).det := by
  have block : (1 - diagonal (fun i : n ↦ if p i then (1 : ℂ) else 0) * (1 - x)).submatrix
        (Equiv.sumCompl p) (Equiv.sumCompl p)
      = fromBlocks (toSquareBlockProp x p) (of fun i j ↦ x i.1 j.1) 0 1 := by
    ext i j
    rw [submatrix_apply, one_sub_diagonal_mul_apply]
    rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp [hi, toSquareBlockProp_def]
    · simp [hi]
    · have ne : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [hi, ne]
      exact one_apply_ne ne
    · by_cases h : i = j <;> simp [hi, hj, one_apply, Subtype.ext_iff, h]
  rw [← det_submatrix_equiv_self (Equiv.sumCompl p), block, det_fromBlocks_zero₂₁, det_one,
    mul_one]
  rfl

/-- Principal minors of a block diagonal matrix multiply. -/
lemma principalMinor_fromBlocks {y : Matrix m m ℂ} {p : n ⊕ m → Prop} [DecidablePred p] :
    principalMinor (fromBlocks x 0 0 y) p =
      principalMinor x (fun i : n ↦ p (Sum.inl i)) *
        principalMinor y (fun j : m ↦ p (Sum.inr j)) := by
  simp only [principalMinor_eq_det]
  rw [← det_fromBlocks_zero₂₁ _ 0]
  congr 1
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [one_sub_diagonal_mul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply] <;>
    simp [one_apply]

@[simp]
theorem principalMinor_blockDiagonal (u : m → Matrix n n ℂ) (p : m × n → Prop) [DecidablePred p] :
    principalMinor ((blockDiagonal u).submatrix Prod.swap Prod.swap) p =
      ∏ τ : m, principalMinor (u τ) fun i : n ↦ p (τ, i) := by
  simp only [principalMinor_eq_det]
  rw [← det_blockDiagonal, ← det_submatrix_equiv_self (Equiv.prodComm m n)]
  congr 1
  ext ⟨s, i⟩ ⟨t, j⟩
  rw [submatrix_apply, one_sub_diagonal_mul_apply]
  change _ = blockDiagonal _ (i, s) (j, t)
  simp only [submatrix_apply, Prod.swap_prod_mk, blockDiagonal_apply, one_sub_diagonal_mul_apply,
    one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Jacobi: multiplying by `x` turns the rows of `x⁻¹` on `p` into rows of `1`, and the rows of `1`
off `p` into rows of `x`. -/
theorem jacobi_complementary_minor (hx : x.det ≠ 0) :
    principalMinor x⁻¹ p = principalMinor x (fun i : n ↦ ¬p i) / x.det := by
  have swap : (1 - diagonal (fun i : n ↦ if p i then (1 : ℂ) else 0) * (1 - x⁻¹)) * x
      = 1 - diagonal (fun i : n ↦ if ¬p i then (1 : ℂ) else 0) * (1 - x) := by
    ext i k
    rw [Matrix.mul_apply, one_sub_diagonal_mul_apply]
    simp only [one_sub_diagonal_mul_apply]
    by_cases hi : p i
    · simp only [if_pos hi, if_neg (not_not_intro hi)]
      rw [← Matrix.mul_apply, nonsing_inv_mul _ hx.isUnit]
    · simp only [if_neg hi, if_pos hi]
      rw [← Matrix.mul_apply, Matrix.one_mul]
  rw [eq_div_iff hx, principalMinor_eq_det, principalMinor_eq_det, ← det_mul, swap]

@[fun_prop]
theorem continuous_principalMinor : Continuous fun y : Matrix n n ℂ ↦ principalMinor y p := by
  simp only [principalMinor_eq_det]
  fun_prop

theorem principalMinor_of_forall (hp : ∀ i : n, p i) : principalMinor x p = x.det :=
  det_submatrix_equiv_self (Equiv.subtypeUnivEquiv hp) x

theorem DiscreteSeries.principalMinor_of_forall_not (hp : ∀ i : n, ¬p i) :
    principalMinor x p = 1 := by
  have : IsEmpty {i // p i} := ⟨fun i ↦ hp i.1 i.2⟩
  exact det_isEmpty

@[simp]
theorem principalMinor_one : principalMinor (1 : Matrix n n ℂ) p = 1 := by
  have h : toSquareBlockProp (1 : Matrix n n ℂ) p = 1 := by
    ext i j
    simp [toSquareBlockProp_def, one_apply, Subtype.ext_iff]
  rw [principalMinor, h, det_one]

@[simp]
theorem principalMinor_transpose : principalMinor xᵀ p = principalMinor x p :=
  det_transpose (toSquareBlockProp x p)

@[simp]
theorem principalMinor_conjTranspose : principalMinor xᴴ p = conj (principalMinor x p) :=
  det_conjTranspose (toSquareBlockProp x p)

/-- If all paths leaving `p` and returning carry a zero factor, minors are multiplicative. -/
theorem principalMinor_mul (h_zero : ∀ i j k : n, p i → ¬p j → p k → x i j = 0 ∨ b j k = 0) :
    principalMinor (x * b) p = principalMinor x p * principalMinor b p := by
  have h : toSquareBlockProp (x * b) p = toSquareBlockProp x p * toSquareBlockProp b p := by
    ext ⟨i, hi⟩ ⟨k, hk⟩
    change ∑ j, x i j * b j k = ∑ j : {j // p j}, x i j * b j k
    rw [← Fintype.sum_subtype_add_sum_subtype p (fun j ↦ x i j * b j k), add_eq_left]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases h_zero i j k hi j.2 hk with h | h <;> simp [h]
  rw [principalMinor, h, det_mul]
  rfl

theorem principalMinor_submatrix (e : m ≃ n) :
    principalMinor (x.submatrix e e) (fun i : m ↦ p (e i)) = principalMinor x p :=
  det_submatrix_equiv_self e.subtypeEquivOfSubtype (x.toSquareBlockProp p)

/-- In `U(diag ε)` the inverse is `J g* J`; on a principal block the signs `J` square away. -/
theorem U.principalMinor_coe_inv : principalMinor ↑g⁻¹ p = conj (principalMinor g p) := by
  rw [U.coe_inv (signMatrix_mul_self _), ← principalMinor_conjTranspose]
  set y : Matrix n n ℂ := (g.val.val)ᴴ with hy
  let d : {i // p i} → ℂ := fun i ↦ ((ε i.1 : ℤ) : ℂ)
  have block : toSquareBlockProp (signMatrix ε * y * signMatrix ε) p
      = diagonal d * toSquareBlockProp y p * diagonal d := by
    ext i j
    simp [signMatrix, d, mul_diagonal, diagonal_mul, toSquareBlockProp_def]
  have sq : (∏ i, d i) * ∏ i, d i = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases Int.units_eq_one_or (ε i.1) with h | h <;> simp [d, h]
  change principalMinor (signMatrix ε * y * signMatrix ε) p = principalMinor y p
  rw [principalMinor, principalMinor, block, det_mul, det_mul, det_diagonal]
  linear_combination (toSquareBlockProp y p).det * sq

theorem U.principalMinor_compl :
    principalMinor g (fun i : n ↦ ¬p i) = g.val.val.det * conj (principalMinor g p) := by
  have h_inv : ((g⁻¹ : USign ε) : Matrix n n ℂ) = (g.val.val : Matrix n n ℂ)⁻¹ := by
    rw [InvMemClass.coe_inv, coe_units_inv]
  have jac := jacobi_complementary_minor (p := p) g.val.det_ne_zero
  rw [← h_inv, U.principalMinor_coe_inv, eq_div_iff g.val.det_ne_zero] at jac
  rw [← jac, mul_comm]

theorem norm_det_le_norm_pow : ‖x.det‖ ≤ ‖x‖ ^ card n := by
  have h := norm_principalMinor_le_pow (x := x) (p := fun _ ↦ True)
  rw [principalMinor_of_forall fun _ ↦ trivial] at h
  simpa using h

end New

end PrincipalMinors

namespace New

/-! ## Hermitian involutions and real coordinates on skew-hermitian matrices -/

section HermitianInvolution

open Matrix Complex

variable {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) (ε : n → ℤˣ)

/-- The complex matrix J is a hermitian involution: J* = J and J² = 1. -/
class IsHermitianInvolution where
  /-- The matrix `J` is hermitian. -/
  isHermitian : J.IsHermitian
  /-- The matrix `J` is an involution: `J² = 1`. -/
  mul_self : J * J = 1

instance : IsHermitianInvolution (signMatrix ε) where
  isHermitian := by
    change (signMatrix ε)ᴴ = signMatrix ε
    rw [signMatrix, diagonal_conjTranspose]
    congr 1
    funext i
    simp
  mul_self := signMatrix_mul_self ε

instance : IsHermitianInvolution (n := n) 1 where
  isHermitian := isHermitian_one
  mul_self := Matrix.one_mul 1

theorem IsHermitianInvolution.det_ne_zero [IsHermitianInvolution J] : J.det ≠ 0 := by
  intro h
  have e := congrArg Matrix.det (IsHermitianInvolution.mul_self (J := J))
  rw [det_mul, h, det_one, mul_zero] at e
  exact zero_ne_one e

/-- The skew-hermitian matrix with real coordinates `y`: the antisymmetric part of `y` is its real
part and the symmetric part its imaginary part, an orthogonal change of coordinates. -/
noncomputable def skewOfReal : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℂ where
  toFun y := of fun a b ↦ ((1 + I) * y a b - (1 - I) * y b a) / if a = b then 2 else √2
  map_add' y z := by
    ext a b
    simp only [of_apply, Matrix.add_apply, ofReal_add]
    ring
  map_smul' t y := by
    ext a b
    simp only [of_apply, Matrix.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply,
      Complex.real_smul]
    ring

/-- The real coordinates `(Re x + Im x)`, rescaled off the diagonal. -/
noncomputable def skewCoords : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℝ where
  toFun x := of fun a b ↦ ((x a b).re + (x a b).im) / if a = b then 1 else √2
  map_add' x y := by
    ext a b
    simp only [of_apply, Matrix.add_apply, add_re, add_im]
    ring
  map_smul' t x := by
    ext a b
    simp only [of_apply, Matrix.smul_apply, smul_re, smul_im, smul_eq_mul, RingHom.id_apply]
    ring

end HermitianInvolution

/-! ## The unitary group of a hermitian involution -/

section UnitaryNorm

open Matrix CStarRing Norms.L2Operator IsHermitianInvolution

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  [IsHermitianInvolution (n := n) J] (g : U J)

theorem IsHermitianInvolution.isUnit : IsUnit J :=
  (isUnit_iff_isUnit_det J).2 (isUnit_iff_ne_zero.2 (IsHermitianInvolution.det_ne_zero J))

theorem IsHermitianInvolution.mem_unitary : J ∈ unitary (Matrix n n ℂ) := by
  have h : star J = J := isHermitian.eq
  rw [Unitary.mem_iff, h]
  exact ⟨mul_self, mul_self⟩

/-- Elements of `U J` preserve volume: `|det g| = 1`. -/
@[simp]
theorem U.norm_det : ‖g.val.val.det‖ = 1 := by
  have h := congrArg Matrix.det (mem_U.1 g.2)
  rw [det_mul, det_mul, det_conjTranspose] at h
  have hJ := IsHermitianInvolution.det_ne_zero J
  have h1 : star g.val.val.det * g.val.val.det = 1 := by
    refine mul_right_cancel₀ hJ ?_
    rw [one_mul]
    linear_combination h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_star, NormOneClass.norm_one] at h2
  nlinarith [norm_nonneg g.val.val.det]

theorem U.norm_inv : ‖g⁻¹.val.val‖ = ‖g.val.val‖ := by
  have one_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty n with h | h
    · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]
      exact zero_le_one
    · exact NormOneClass.norm_one.le
  have hJ : ‖J‖ ≤ 1 := by
    have h : ‖J‖ * ‖J‖ ≤ 1 := by
      rw [← norm_star_mul_self, show star J = J from isHermitian.eq, mul_self]
      exact one_le
    nlinarith [norm_nonneg J]
  have le : ∀ h : U J, ‖h⁻¹.val.val‖ ≤ ‖h.val.val‖ := by
    intro h
    have e : h⁻¹.val.val = J * h.val.valᴴ * J := U.coe_inv mul_self h
    calc ‖h⁻¹.val.val‖ ≤ ‖J‖ * ‖h.val.valᴴ‖ * ‖J‖ := by
          rw [e]
          exact (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖h.val.val‖ * 1 := by
          rw [l2_opNorm_conjTranspose]
          gcongr
      _ = ‖h.val.val‖ := by rw [one_mul, mul_one]
  refine le_antisymm (le g) ?_
  simpa using le g⁻¹

/-- A volume-preserving map stretches some vector by at least `1`. -/
theorem U.one_le_norm [Nonempty n] : 1 ≤ ‖g.val.val‖ := by
  have h := norm_det_le_norm_pow (x := g.val.val)
  rw [U.norm_det g] at h
  exact (one_le_pow_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 h

end UnitaryNorm

end New
