import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.Weil.Construction.WeilData
import Lib.General.LinearAlgebra.HermitianMatrices

/-!
# Gram–Schmidt, tight frames, polar decomposition in U(p,q), forms representing one

Gram–Schmidt is Cholesky factorisation of the Gram matrix after sorting the columns by weight. The
polar decomposition is found by diagonalising `g* g = U diag(d) U*`: the relation `J P J = P⁻¹` only
links eigenvalues `d` and `1/d`, so `log d` changes sign under `J`. Accretivity (`Re v* z v > 0`) is
handled on the quadratic form and its openness by compactness of the unit sphere.
-/

/-! ## Gram–Schmidt with a block triangular change of basis -/

section GramSchmidt

open Matrix ComplexOrder

/-- The columns of a matrix with a left inverse become orthonormal after a block triangular change
of basis. -/
lemma New.exists_orthonormal_mul {n k α : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    [LinearOrder α] (wt : k → α) {X : Matrix n k ℂ} (hX : HasLeftInv X) :
    ∃ b : GL k ℂ, b.val.BlockTriangular wt ∧ (X * b.val)ᴴ * (X * b.val) = 1 := by
  obtain ⟨L, hL⟩ := hX
  have inj : Function.Injective X.mulVec :=
    Function.LeftInverse.injective (g := L.mulVec) fun v ↦ by simp [hL]
  -- list the columns by decreasing weight
  let e : Fin (Fintype.card k) ≃ k :=
    (Tuple.sort (OrderDual.toDual ∘ wt ∘ (Fintype.equivFin k).symm)).trans (Fintype.equivFin k).symm
  have anti : ∀ a c : Fin (Fintype.card k), c ≤ a → wt (e a) ≤ wt (e c) := fun a c h ↦
    Tuple.monotone_sort (OrderDual.toDual ∘ wt ∘ (Fintype.equivFin k).symm) h
  set G : Matrix (Fin (Fintype.card k)) (Fin (Fintype.card k)) ℂ := (Xᴴ * X).submatrix e e with hG
  have hGpd : G.PosDef := (PosDef.conjTranspose_mul_self X inj).submatrix e.injective
  obtain ⟨Γ, tri, orth⟩ := New.exists_lowerTriangular_conjTranspose_mul_mul_eq_one hGpd
  set B : Matrix k k ℂ := Γ.submatrix e.symm e.symm with hB
  have gram : (X * B)ᴴ * (X * B) = 1 := by
    have h1 : (X * B)ᴴ * (X * B) = Bᴴ * (Xᴴ * X) * B := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    have h2 : Xᴴ * X = G.submatrix e.symm e.symm := by
      ext i j
      simp [hG]
    rw [h1, h2, hB, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, orth,
      submatrix_one_equiv]
  have left : (X * B)ᴴ * X * B = 1 := by rw [Matrix.mul_assoc]; exact gram
  refine ⟨⟨B, (X * B)ᴴ * X, mul_eq_one_comm.1 left, left⟩, fun i j hij ↦ ?_, gram⟩
  refine tri _ _ (lt_of_not_ge fun h ↦ ?_)
  have := anti _ _ h
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  exact hij.not_ge this

end GramSchmidt

/-! ## Tight frames in the lattice 𝔞₀ -/

namespace New

variable {E I : Type} [Field E] [CMType E] [WeilData E] (w : I → E) [Fintype I]

/-- The finite image of a family w of elements of E: the finite adelic vector α⁻¹w, with α the
idele of the Weil data. -/
noncomputable def finiteImage : (I → E) →ₗ[E] I → 𝔸f E :=
  ((WeilData.α (E := E))⁻¹.val • Algebra.linearMap E (𝔸f E)).compLeft I

/-- The w_i lie in the lattice E ∩ αÔ and, with multiplicities m_i, form a tight frame of bound M. -/
structure IsTightFrame (m : I → ℕ) (M : ℕ) : Prop where
  /-- Each w_i lies in the lattice E ∩ αÔ. -/
  finiteImage_mem : ∀ i : I, finiteImage w i ∈ Ô E
  /-- The matrix ∑ m_i Φσ(w_i)·conj(Φτ(w_i)) is M times the identity. -/
  sum_mul_conj : ∀ σ τ : NumberField.InfinitePlace E,
    ∑ i : I, m i * (Φ σ (w i) * starRingEnd ℂ (Φ τ (w i))) = if σ = τ then (M : ℂ) else 0

/-- A weighted tight frame is a tight frame of repeated vectors. -/
lemma IsTightFrame.repeat_vectors {m : I → ℕ} {M : ℕ} (hw : IsTightFrame w m M) :
    IsTightFrame (fun x : Σ i : I, Fin (m i) ↦ w x.1) 1 M := by
  refine ⟨fun x ↦ hw.finiteImage_mem x.1, fun σ τ ↦ ?_⟩
  rw [← hw.sum_mul_conj σ τ, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Finset.sum_const, nsmul_eq_mul]

end New

/-! ## Polar decomposition in U(p,q) and accretive matrices -/

section PolarDecomposition

open New Matrix ComplexOrder IsHermitianInvolution U

variable {n : Type _} [Fintype n] [DecidableEq n]

/-- Polar decomposition in `U(diag ε)`: `g = k z` with `k` unitary and `z = exp H` positive. -/
theorem New.exists_polar {ε : n → ℤˣ} (g : USign ε) :
    ∃ (k : maxCompactU ε) (z : USign ε), z.val.val.PosDef ∧ g = k * z ∧ z ∈ Set.range expU := by
  set J : Matrix n n ℂ := signMatrix ε with hJ
  have JJ : J * J = 1 := signMatrix_mul_self ε
  have Jh : Jᴴ = J := IsHermitianInvolution.isHermitian
  set A : Matrix n n ℂ := g.val.val with hA
  set P : Matrix n n ℂ := Aᴴ * A with hPdef
  have Ainj : Function.Injective A.mulVec :=
    mulVec_injective_of_isUnit g.val.isUnit
  have hP : P.PosDef := PosDef.conjTranspose_mul_self A Ainj
  -- `J P J` inverts `P`
  have form : Aᴴ * J * A = J := mem_U.1 g.2
  have AJA : A * J * Aᴴ = J := by
    have h1 : A * (J * Aᴴ * J) = 1 := by
      have e : (g⁻¹).val.val = J * Aᴴ * J := U.coe_inv JJ g
      rw [← e, hA]
      exact g.val.mul_inv
    calc A * J * Aᴴ = A * (J * Aᴴ * J) * J := by
          simp only [Matrix.mul_assoc, JJ, Matrix.mul_one]
      _ = J := by rw [h1, Matrix.one_mul]
  have PJPJ : P * J * P * J = 1 := by
    calc P * J * P * J = Aᴴ * (A * J * Aᴴ) * A * J := by simp only [hPdef, Matrix.mul_assoc]
      _ = 1 := by rw [AJA, form, JJ]
  -- diagonalise `P`
  set V : Matrix n n ℂ := (hP.1.eigenvectorUnitary : Matrix n n ℂ) with hV
  set d : n → ℝ := hP.1.eigenvalues with hd
  have dpos : ∀ i, 0 < d i := fun i ↦ hP.eigenvalues_pos i
  have VhV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
  have VVh : V * Vᴴ = 1 := Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
  set D : Matrix n n ℂ := diagonal fun i ↦ (d i : ℂ) with hD
  have PD : P = V * D * Vᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hP.1.spectral_theorem
  have cancel : ∀ M : Matrix n n ℂ, Vᴴ * (V * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, VhV, Matrix.one_mul]
  have cancel' : ∀ M : Matrix n n ℂ, V * (Vᴴ * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, VVh, Matrix.one_mul]
  set W : Matrix n n ℂ := Vᴴ * J * V with hW
  have WW : W * W = 1 := by
    simp only [hW, Matrix.mul_assoc, cancel']
    rw [← Matrix.mul_assoc J J, JJ, Matrix.one_mul, VhV]
  have WDWD : W * D * (W * D) = 1 := by
    have key : D * W * D * W = 1 := by
      have e : Vᴴ * (P * J * P * J) * V = D * W * D * W := by
        simp only [PD, hW, Matrix.mul_assoc, cancel]
      rw [← e, PJPJ, Matrix.mul_one, VhV]
    have h1 : D * (W * D * W) = 1 := by simpa only [Matrix.mul_assoc] using key
    have h2 : W * D * W * D = 1 := mul_eq_one_comm.1 h1
    simpa only [Matrix.mul_assoc] using h2
  have DW : ∀ i j, W i j * (d j : ℂ) * (d i : ℂ) = W i j := by
    have h : W * D = D⁻¹ * W := by
      have h1 : D⁻¹ = W * D * W := by
        refine inv_eq_left_inv ?_
        simpa only [Matrix.mul_assoc] using WDWD
      rw [h1, Matrix.mul_assoc (W * D), WW, Matrix.mul_one]
    have Ddet : IsUnit D.det := by
      rw [hD, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      exact fun i _ ↦ by exact_mod_cast (dpos i).ne'
    have h' : D * (W * D) = W := by
      rw [h, ← Matrix.mul_assoc, mul_nonsing_inv _ Ddet, Matrix.one_mul]
    intro i j
    have e := congrFun₂ h' i j
    rw [hD, diagonal_mul, mul_diagonal] at e
    linear_combination e
  set Lam : Matrix n n ℂ := diagonal fun i ↦ ((Real.log (d i) / 2 : ℝ) : ℂ) with hLam
  have anti : W * Lam + Lam * W = 0 := by
    ext i j
    rw [Matrix.add_apply, hLam, mul_diagonal, diagonal_mul, Matrix.zero_apply]
    by_cases hw : W i j = 0
    · simp [hw]
    have h1 : (d j : ℂ) * (d i : ℂ) = 1 := by
      refine mul_left_cancel₀ hw ?_
      rw [mul_one, ← mul_assoc]
      exact DW i j
    have h2 : d j * d i = 1 := by exact_mod_cast h1
    have h3 := congrArg Real.log h2
    rw [Real.log_mul (dpos j).ne' (dpos i).ne', Real.log_one] at h3
    have h4 : Real.log (d j) / 2 + Real.log (d i) / 2 = 0 := by linarith
    have h5 : ((Real.log (d j) / 2 : ℝ) : ℂ) + ((Real.log (d i) / 2 : ℝ) : ℂ) = 0 := by
      exact_mod_cast h4
    linear_combination (W i j) * h5
  set H : Matrix n n ℂ := V * Lam * Vᴴ with hH
  have Hh : Hᴴ = H := by
    have hl : Lamᴴ = Lam := by
      rw [hLam, diagonal_conjTranspose]
      congr 1
      funext i
      exact Complex.conj_ofReal _
    rw [hH, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hl,
      Matrix.mul_assoc]
  have JV : J = V * W * Vᴴ := by
    simp only [hW, Matrix.mul_assoc, cancel', VVh, Matrix.mul_one]
  have mem : Hᴴ * J + J * H = 0 := by
    have e : H * J + J * H = V * (W * Lam + Lam * W) * Vᴴ := by
      rw [JV]
      simp only [hH, Matrix.mul_assoc, cancel, Matrix.mul_add, Matrix.add_mul]
      exact add_comm _ _
    rw [Hh, e, anti, Matrix.mul_zero, Matrix.zero_mul]
  let z : USign ε := expU ⟨H, mem⟩
  -- the exponential is taken in the eigenbasis
  have zval : z.val.val = V * diagonal (fun i ↦ (√(d i) : ℂ)) * Vᴴ := by
    have h1 : z.val.val = NormedSpace.exp H := rfl
    have Vinv : V⁻¹ = Vᴴ := inv_eq_left_inv VhV
    have Vunit : IsUnit V := (isUnit_iff_isUnit_det V).2 (isUnit_det_of_left_inverse VhV)
    rw [h1, hH, ← Vinv, Matrix.exp_conj V Lam Vunit, hLam, Matrix.exp_diagonal]
    refine congrArg (fun M ↦ V * M * V⁻¹) (congrArg diagonal (funext fun i ↦ ?_))
    rw [Pi.exp_apply, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (dpos i)]
    ring_nf
  have z_pos : z.val.val.PosDef := by
    rw [zval]
    have hdiag : (diagonal fun i ↦ (√(d i) : ℂ)).PosDef :=
      posDef_diagonal_iff.2 fun i ↦ by exact_mod_cast Real.sqrt_pos.2 (dpos i)
    refine hdiag.mul_mul_conjTranspose_same ?_
    refine Function.LeftInverse.injective (g := fun v ↦ v ᵥ* Vᴴ) fun v ↦ ?_
    rw [vecMul_vecMul, VVh, vecMul_one]
  have z_sq : z.val.val * z.val.val = P := by
    have sq : (diagonal fun i ↦ (√(d i) : ℂ)) * (diagonal fun i ↦ (√(d i) : ℂ)) = D := by
      rw [diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i ↦ ?_)
      exact_mod_cast Real.mul_self_sqrt (dpos i).le
    rw [zval, PD, ← sq]
    simp only [Matrix.mul_assoc, cancel]
  have zinv : (z⁻¹).val.val = (z.val.val)⁻¹ := by
    rw [InvMemClass.coe_inv, coe_units_inv]
  have zdet : IsUnit z.val.val.det := z.val.val.isUnit_iff_isUnit_det.1 z.val.isUnit
  have k_mem : g * z⁻¹ ∈ maxCompactU ε := by
    change (g * z⁻¹).val ∈ U (1 : Matrix n n ℂ)
    rw [mem_U]
    have e : (g * z⁻¹).val.val = A * (z.val.val)⁻¹ := by rw [← zinv]; rfl
    have zh : ((z.val.val)⁻¹)ᴴ = (z.val.val)⁻¹ := z_pos.inv.isHermitian.eq
    rw [Matrix.mul_one, e, conjTranspose_mul, zh]
    calc (z.val.val)⁻¹ * Aᴴ * (A * (z.val.val)⁻¹)
        = (z.val.val)⁻¹ * P * (z.val.val)⁻¹ := by simp only [hPdef, Matrix.mul_assoc]
      _ = ((z.val.val)⁻¹ * z.val.val) * (z.val.val * (z.val.val)⁻¹) := by
          rw [← z_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul _ zdet, mul_nonsing_inv _ zdet, Matrix.one_mul]
  exact ⟨⟨g * z⁻¹, k_mem⟩, z, z_pos, (inv_mul_cancel_right g z).symm, ⟨_, rfl⟩⟩

/-- `Re v* (z + z*) v = 2 Re v* z v`. -/
lemma Matrix.re_form_add_conjTranspose (z : Matrix n n ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ (z + zᴴ) *ᵥ v).re = 2 * (star v ⬝ᵥ z *ᵥ v).re := by
  have h : star v ⬝ᵥ zᴴ *ᵥ v = star (star v ⬝ᵥ z *ᵥ v) := by
    rw [star_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  rw [add_mulVec, dotProduct_add, Complex.add_re, h, Complex.star_def, Complex.conj_re]
  ring

/-- Accretive means that the real part of the quadratic form is positive. -/
lemma Matrix.isAccretive_iff_re_pos {z : Matrix n n ℂ} :
    z.IsAccretive ↔ ∀ v : n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ z *ᵥ v).re := by
  have herm : (z + zᴴ).IsHermitian := isHermitian_add_transpose_self z
  constructor
  · intro h v hv
    have h1 := (Complex.pos_iff.1 (PosDef.dotProduct_mulVec_pos h hv)).1
    rw [re_form_add_conjTranspose] at h1
    linarith
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos herm fun v hv ↦
      Complex.pos_iff.2 ⟨?_, (herm.im_star_dotProduct_mulVec_self v).symm⟩
    rw [re_form_add_conjTranspose]
    have := h v hv
    linarith

/-- Accretivity is an open condition: minimise over the compact unit sphere. -/
theorem Matrix.IsAccretive.setOf_mem_nhds {z : Matrix n n ℂ} (hz : z.IsAccretive) :
    {y : Matrix n n ℂ | y.IsAccretive} ∈ nhds z := by
  let S : Set (n → ℂ) := Metric.sphere 0 1
  have sphere : ∀ y : Matrix n n ℂ,
      (∀ v ∈ S, 0 < (star v ⬝ᵥ (y + yᴴ) *ᵥ v).re) → y.IsAccretive := by
    intro y h
    rw [isAccretive_iff_re_pos]
    intro v hv
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    set t : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ) with ht
    have hu : t • v ∈ S := by
      simp [S, ht, norm_smul, hn.ne']
    have h1 := h _ hu
    have ts : star t = t := Complex.conj_ofReal _
    have scale : star (t • v) ⬝ᵥ (y + yᴴ) *ᵥ (t • v)
        = (((‖v‖⁻¹) ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ (y + yᴴ) *ᵥ v) := by
      rw [star_smul, ts, mulVec_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, ht]
      push_cast
      ring
    rw [scale, Complex.re_ofReal_mul, re_form_add_conjTranspose] at h1
    have h2 := pos_of_mul_pos_right h1 (sq_nonneg _)
    linarith
  have cont : Continuous fun q : Matrix n n ℂ × (n → ℂ) ↦
      (star q.2 ⬝ᵥ (q.1 + q.1ᴴ) *ᵥ q.2).re :=
    Complex.continuous_re.comp ((continuous_star.comp continuous_snd).dotProduct
      ((continuous_fst.add continuous_fst.matrix_conjTranspose).matrix_mulVec continuous_snd))
  have nearby : ∀ᶠ y in nhds z, ∀ v ∈ S, 0 < (star v ⬝ᵥ (y + yᴴ) *ᵥ v).re := by
    refine (isCompact_sphere (0 : n → ℂ) 1).eventually_forall_of_forall_eventually fun v hv ↦ ?_
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have h0 : 0 < (star v ⬝ᵥ (z + zᴴ) *ᵥ v).re :=
      (Complex.pos_iff.1 (PosDef.dotProduct_mulVec_pos hz hv0)).1
    exact (isOpen_Ioi.preimage cont).mem_nhds (x := (z, v)) h0
  filter_upwards [nearby] with y hy
  exact sphere y hy

/-- The weighted product of principal minors of an accretive matrix does not vanish. -/
@[simp]
theorem Matrix.IsAccretive.weightMinors_ne_zero {z : Matrix n n ℂ} (hz : z.IsAccretive)
    (w : n → ℤ) : weightMinors w z ≠ 0 := by
  have minor : ∀ t : ℤ, principalMinor z (fun i ↦ t ≤ w i) ≠ 0 := by
    intro t
    have h : (z.submatrix (Subtype.val : {i // t ≤ w i} → n) Subtype.val).IsAccretive :=
      PosDef.submatrix hz Subtype.val_injective
    exact IsAccretive.det_ne_zero h
  refine finprod_ne_zero fun t ↦ div_ne_zero (minor t) ?_
  split_ifs
  exacts [IsAccretive.det_ne_zero hz, one_ne_zero]

@[simp]
lemma Matrix.IsAccretive.conjTranspose_mul_mul {z k : Matrix n n ℂ} (hz : z.IsAccretive)
    (hk : k.det ≠ 0) : (kᴴ * z * k).IsAccretive := by
  rw [isAccretive_iff_re_pos] at hz ⊢
  intro v hv
  rw [New.star_dotProduct_conj_mulVec]
  refine hz _ fun h ↦ hv ?_
  exact mulVec_injective_of_det_ne_zero hk (by rw [h, mulVec_zero])

/-- If `k⁻¹ z` is accretive then so is its inverse `z⁻¹ k`: at `w = z⁻¹ k v` the two forms are
complex conjugates. -/
theorem Matrix.IsAccretive.det_ne_zero_and_inv_mul {z k : Matrix n n ℂ}
    (h_accr : (k⁻¹ * z).IsAccretive) : z.det ≠ 0 ∧ (z⁻¹ * k).IsAccretive := by
  have h0 := IsAccretive.det_ne_zero h_accr
  rw [det_mul, det_nonsing_inv] at h0
  obtain ⟨hk', hz⟩ := mul_ne_zero_iff.1 h0
  have hk : k.det ≠ 0 := fun h ↦ hk' (by rw [h, Ring.inverse_zero])
  refine ⟨hz, isAccretive_iff_re_pos.2 fun v hv ↦ ?_⟩
  set w : n → ℂ := (z⁻¹ * k) *ᵥ v with hw
  have back : (k⁻¹ * z) *ᵥ w = v := by
    rw [hw, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc z,
      mul_nonsing_inv _ hz.isUnit, Matrix.one_mul, nonsing_inv_mul _ hk.isUnit, one_mulVec]
  have wne : w ≠ 0 := fun h ↦ hv (by rw [← back, h, mulVec_zero])
  have pos := isAccretive_iff_re_pos.1 h_accr w wne
  rw [back] at pos
  have conj : star v ⬝ᵥ w = star (star w ⬝ᵥ v) := star_dotProduct v w
  rw [conj, Complex.star_def, Complex.conj_re]
  exact pos

/-- The block diagonal part `B = (g + J g J)/2` satisfies `g⁻¹ B = (1 + g⁻¹ g⁻*)/2 > 0`. -/
@[simp]
theorem New.isAccretive_blockDiagPart_inv_mul {ε : n → ℤˣ} (g : USign ε) :
    (blockDiagPart ε g).det ≠ 0 ∧ ((blockDiagPart ε g)⁻¹ * g).IsAccretive := by
  set J : Matrix n n ℂ := signMatrix ε with hJ
  set A : Matrix n n ℂ := g.val.val with hA
  have JJ : J * J = 1 := signMatrix_mul_self ε
  have Jh : Jᴴ = J := IsHermitianInvolution.isHermitian
  have half : blockDiagPart ε A = (2 : ℂ)⁻¹ • (A + J * A * J) := by
    ext i j
    have e : (J * A * J) i j = ((ε i : ℤ) : ℂ) * A i j * ((ε j : ℤ) : ℂ) := by
      simp [hJ, signMatrix, mul_diagonal, diagonal_mul]
    have l : blockDiagPart ε A i j = if ε i = ε j then A i j else 0 := rfl
    rw [l, Matrix.smul_apply, Matrix.add_apply, e]
    rcases Int.units_eq_one_or (ε i) with hi | hi <;>
      rcases Int.units_eq_one_or (ε j) with hj | hj <;>
      simp [hi, hj, show ((1 : ℤˣ) ≠ -1) by decide, show ((-1 : ℤˣ) ≠ 1) by decide] <;> ring
  have inv : A⁻¹ = J * Aᴴ * J := by
    refine inv_eq_right_inv ?_
    have e : (g⁻¹).val.val = J * Aᴴ * J := U.coe_inv JJ g
    rw [← e, hA]
    exact g.val.mul_inv
  have JAJ : J * A * J = (A⁻¹)ᴴ := by
    rw [inv, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Jh,
      Matrix.mul_assoc]
  have Adet : IsUnit A.det := A.isUnit_iff_isUnit_det.1 g.val.isUnit
  refine IsAccretive.det_ne_zero_and_inv_mul (isAccretive_iff_re_pos.2 fun v hv ↦ ?_)
  set C : Matrix n n ℂ := (A⁻¹)ᴴ with hC
  have prod : A⁻¹ * blockDiagPart ε A = (2 : ℂ)⁻¹ • (1 + Cᴴ * C) := by
    rw [half, JAJ, Matrix.mul_smul, Matrix.mul_add, nonsing_inv_mul _ Adet, hC,
      conjTranspose_conjTranspose]
  have value : star v ⬝ᵥ (Cᴴ * C) *ᵥ v = star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  have p1 : (0 : ℂ) < star v ⬝ᵥ v := dotProduct_star_self_pos_iff.2 hv
  have p2 : (0 : ℂ) ≤ star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := dotProduct_star_self_nonneg _
  have r1 := (Complex.pos_iff.1 p1).1
  have r2 := (Complex.nonneg_iff.1 p2).1
  rw [prod, smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul, dotProduct_add, value,
    smul_eq_mul, show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    Complex.add_re]
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg r1 r2)

end PolarDecomposition

/-! ## Hermitian forms that represent one -/

section HermitianRepresentsOne

open Matrix ComplexOrder

/-- A hermitian form that is positive somewhere on `S` takes the value `1` on `S`: rescale. -/
lemma New.exists_mem_dotProduct_mulVec_eq_one {m : Type*} [Fintype m] {β : Matrix m m ℂ}
    (hβ : β.IsHermitian) (S : Submodule ℂ (m → ℂ)) (hS : ¬∀ v ∈ S, star v ⬝ᵥ β *ᵥ v ≤ 0) :
    ∃ v ∈ S, star v ⬝ᵥ β *ᵥ v = 1 := by
  push Not at hS
  obtain ⟨v, hv, hpos⟩ := hS
  set q : ℂ := star v ⬝ᵥ β *ᵥ v with hq
  have qim : q.im = 0 := hβ.im_star_dotProduct_mulVec_self v
  have qre : 0 < q.re := by
    by_contra h
    exact hpos (Complex.le_def.2 ⟨not_lt.1 h, qim⟩)
  let t : ℂ := ((√q.re)⁻¹ : ℝ)
  refine ⟨t • v, S.smul_mem _ hv, ?_⟩
  have ts : star t = t := Complex.conj_ofReal _
  have scale : star (t • v) ⬝ᵥ β *ᵥ (t • v) = t * t * q := by
    rw [star_smul, ts, mulVec_smul, smul_dotProduct, dotProduct_smul, hq]
    simp only [smul_eq_mul, mul_assoc]
  have hqr : q = (q.re : ℂ) := Complex.ext (by simp) (by simpa using qim)
  have key : (√q.re)⁻¹ * (√q.re)⁻¹ * q.re = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt qre.le, inv_mul_cancel₀ qre.ne']
  rw [scale, hqr]
  simp only [t, Complex.ofReal_re]
  exact_mod_cast key

end HermitianRepresentsOne
