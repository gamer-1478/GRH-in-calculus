import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.General.LinearAlgebra.HermiteForm

/-!
# Rows and columns of integral matrices, primitive matrices and partner functions

The index set is split by `e : b ⊕ a ≃ n`. Columns `b` of `k` and rows `a` of `k⁻¹` are the two
halves of the linear equations `k k⁻¹ = 1 = k⁻¹ k`; all identities below are blocks of these.
-/

noncomputable section

/-- A square matrix is invertible if its image under a local homomorphism is: test the
determinant. -/
lemma New.isUnit_of_mapMatrix {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {S : Type*}
    [CommRing S] (f : R →+* S) [IsLocalHom f] {M : Matrix n n R}
    (h_map : IsUnit (f.mapMatrix M)) : IsUnit M := by
  have h : IsUnit (f M.det) := by
    rw [f.map_det]
    exact (Matrix.isUnit_iff_isUnit_det _).1 h_map
  exact (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_of_map_unit f _ h)

namespace New

open Matrix Function

section Blocks

variable {R a b n : Type} [CommRing R]
  [Fintype n] [DecidableEq n] (O : Subring R) {y : Matrix n b R} (e : b ⊕ a ≃ n) (k : GL n R)

/-- The rows `a` of `k⁻¹`. -/
abbrev invLastRows : Matrix a n R := k⁻¹.val.submatrix (e ∘ Sum.inr) id

/-- The columns `b` of `k`. -/
abbrev firstCols : Matrix n b R := k.val.submatrix id (e ∘ Sum.inl)

/-- `Φ`, `Ψ` are supported on the two blocks of `k ∈ GL_n(O)` and differ by `χ (det k)`. -/
structure AreMatched (χ : MulChar R ℂ) (Φ : Matrix a n R → ℂ) (Ψ : Matrix n b R → ℂ) where
  /-- Support of `Φ`. -/
  supp_left (x : Matrix a n R) : Φ x ≠ 0 → ∃ k ∈ intGL n O, x = invLastRows e k
  /-- Support of `Ψ`. -/
  supp_right (y : Matrix n b R) : Ψ y ≠ 0 → ∃ k ∈ intGL n O, y = firstCols e k
  /-- The relation between the two values. -/
  apply_eq : ∀ k ∈ intGL n O, Φ (invLastRows e k) = χ k.val.det * Ψ (firstCols e k)

variable {O}

/-- For `k ∈ GL n R`, the rows `b` of `k⁻¹`. -/
abbrev invFirstRows : Matrix b n R := k⁻¹.val.submatrix (e ∘ Sum.inl) id

lemma invFirstRows_mul_firstCols [DecidableEq b] : invFirstRows e k * firstCols e k = 1 := by
  ext i j
  have h := congrFun₂ (show k⁻¹.val * k.val = 1 from k.inv_mul) (e (.inl i)) (e (.inl j))
  refine h.trans ?_
  simp [one_apply, e.injective.eq_iff]

lemma invLastRows_invTransposeGL :
    invLastRows e (invTransposeGL k) = (firstCols ((Equiv.sumComm a b).trans e) k)ᵀ :=
  rfl

lemma transpose_invLastRows :
    (invLastRows e k)ᵀ = firstCols ((Equiv.sumComm a b).trans e) (invTransposeGL k) :=
  rfl

lemma hasLeftInv_invLastRows_transpose [DecidableEq a] : HasLeftInv (invLastRows e k)ᵀ := by
  rw [transpose_invLastRows]
  exact ⟨_, invFirstRows_mul_firstCols _ _⟩

omit [DecidableEq n] in
lemma IsPrimitiveMatrix.mul_iff [DecidableEq a] [Fintype b] [DecidableEq b]
    {x : Matrix b a R} (hy_prim : IsPrimitiveMatrix O y) :
    IsPrimitiveMatrix O (y * x) ↔ IsPrimitiveMatrix O x := by
  obtain ⟨hy, L, hL_int, hL⟩ := hy_prim
  have h_cancel {c : Type} (z : Matrix b c R) : L * (y * z) = z := by
    rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
  constructor
  · rintro ⟨hyx, M, hM_int, hM⟩
    refine ⟨?_, M * y, hM_int.mul hy, (Matrix.mul_assoc _ _ _).trans hM⟩
    have h := hL_int.mul hyx
    rwa [h_cancel] at h
  · rintro ⟨hx, M, hM_int, hM⟩
    refine ⟨hy.mul hx, M * L, hM_int.mul hL_int, ?_⟩
    rw [Matrix.mul_assoc, h_cancel, hM]

lemma isPrimitiveMatrix_iff_mem_intGL : IsPrimitiveMatrix O k.val ↔ k ∈ intGL n O := by
  rw [mem_intGL]
  constructor
  · rintro ⟨hk, L, hL_int, hL⟩
    have h : k⁻¹.val = L :=
      calc k⁻¹.val = L * k.val * k⁻¹.val := by rw [hL, Matrix.one_mul]
        _ = L := by rw [Matrix.mul_assoc, k.mul_inv, Matrix.mul_one]
    exact ⟨hk, fun i j ↦ h ▸ hL_int i j⟩
  · rintro ⟨hk, hk'⟩
    exact ⟨hk, k⁻¹.val, hk', k.inv_mul⟩

lemma isPrimitiveMatrix_firstCols [DecidableEq b] {k : GL n R} (hk : k ∈ intGL n O) :
    IsPrimitiveMatrix O (firstCols e k) :=
  ⟨fun i j ↦ (mem_intGL.1 hk).1 i (e (.inl j)), invFirstRows e k,
    fun i j ↦ (mem_intGL.1 hk).2 (e (.inl i)) j, invFirstRows_mul_firstCols e k⟩

lemma exists_invLastRows_iff_transpose {x : Matrix a n R} :
    (∃ k ∈ intGL n O, x = invLastRows e k) ↔
      ∃ k ∈ intGL n O, xᵀ = firstCols (Equiv.trans (Equiv.sumComm a b) e) k := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨invTransposeGL k, (invTransposeGL_mem_intGL k).2 hk, transpose_invLastRows e k⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨invTransposeGL k, (invTransposeGL_mem_intGL k).2 hk, ?_⟩
    rw [invLastRows_invTransposeGL, ← h, transpose_transpose]

lemma invLastRows_mul_firstCols : invLastRows e k * firstCols e k = 0 := by
  ext i j
  have h := congrFun₂ (show k⁻¹.val * k.val = 1 from k.inv_mul) (e (.inr i)) (e (.inl j))
  refine h.trans (one_apply_ne fun h ↦ ?_)
  exact Sum.inr_ne_inl (e.injective h)

variable [Fintype a] [Fintype b]

/-- Times `k`, the completed square matrix is block upper triangular with diagonal blocks
`s (columns b of k)` and `1`. -/
lemma det_fromRows_invLastRows [DecidableEq a] [DecidableEq b] (s : Matrix b n R) :
    ((fromRows s (invLastRows e k)).submatrix e.symm id).det * k.val.det =
      (s * firstCols e k).det := by
  set T := (fromRows s (invLastRows e k)).submatrix e.symm id with hT
  have h_blocks : (T * k.val).submatrix e e =
      fromBlocks (s * firstCols e k) (s * k.val.submatrix id (e ∘ Sum.inr)) 0 1 := by
    ext (i | i) (j | j)
    · simp [hT, mul_apply]
    · simp [hT, mul_apply]
    · have h := congrFun₂ (invLastRows_mul_firstCols e k) i j
      simpa [hT, mul_apply] using h
    · have h := congrFun₂ (show k⁻¹.val * k.val = 1 from k.inv_mul) (e (.inr i)) (e (.inr j))
      simpa [hT, mul_apply, one_apply, e.injective.eq_iff] using h
  rw [← det_mul, ← det_submatrix_equiv_self e, h_blocks, det_fromBlocks_zero₂₁, det_one, mul_one]

lemma firstCols_mul_invFirstRows_mul (h_kill : invLastRows e k * y = 0) :
    firstCols e k * (invFirstRows e k * y) = y := by
  have h_sum : firstCols e k * invFirstRows e k +
      k.val.submatrix id (e ∘ Sum.inr) * invLastRows e k = 1 := by
    ext i j
    rw [← show k.val * k⁻¹.val = 1 from k.mul_inv, Matrix.add_apply, mul_apply, mul_apply,
      mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  have h := congrArg (· * y) h_sum
  simpa [Matrix.add_mul, Matrix.mul_assoc, h_kill] using h

variable [DecidableEq a] [DecidableEq b]

/-- Multiply `k` by the block diagonal matrix `diag(g, f⁻¹)`. -/
lemma exists_firstCols_eq_mul (O : Subring R) (g : GL b R) (hg : g ∈ intGL b O) (f : GL a R)
    (hf : f ∈ intGL a O) (hk : k ∈ intGL n O) :
    ∃ j ∈ intGL n O,
      firstCols e j = firstCols e k * g.val ∧
      invLastRows e j = f.val * invLastRows e k ∧
      j.val.det * f.val.det = k.val.det * g.val.det := by
  let D (X : Matrix b b R) (Y : Matrix a a R) : Matrix n n R :=
    (fromBlocks X 0 0 Y).submatrix e.symm e.symm
  have hD (X X' : Matrix b b R) (Y Y' : Matrix a a R) (hX : X * X' = 1) (hY : Y * Y' = 1) :
      D X Y * D X' Y' = 1 := by
    simp only [D]
    rw [submatrix_mul_equiv, fromBlocks_multiply]
    simp [hX, hY]
  let d : GL n R := ⟨D g.val f⁻¹.val, D g⁻¹.val f.val, hD _ _ _ _ g.mul_inv f.inv_mul,
    hD _ _ _ _ g.inv_mul f.mul_inv⟩
  have h_int (X : Matrix b b R) (Y : Matrix a a R) (hX : ∀ i j, X i j ∈ O)
      (hY : ∀ i j, Y i j ∈ O) (i j : n) : D X Y i j ∈ O := by
    simp only [D, submatrix_apply]
    rcases e.symm i with p | p <;> rcases e.symm j with q | q
    exacts [hX p q, O.zero_mem, O.zero_mem, hY p q]
  have hd : d ∈ intGL n O := mem_intGL.2
    ⟨h_int _ _ (mem_intGL.1 hg).1 (mem_intGL.1 hf).2,
      h_int _ _ (mem_intGL.1 hg).2 (mem_intGL.1 hf).1⟩
  refine ⟨k * d, mul_mem hk hd, ?_, ?_, ?_⟩
  · ext i c
    change ∑ x, k.val i x * D g.val f⁻¹.val x (e (.inl c)) = ∑ c', k.val i (e (.inl c')) * g.val c' c
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp [D]
  · ext i c
    have h : (k * d)⁻¹.val = D g⁻¹.val f.val * k⁻¹.val := by
      rw [_root_.mul_inv_rev, Units.val_mul]
      rfl
    change (k * d)⁻¹.val (e (.inr i)) c = ∑ i', f.val i i' * k⁻¹.val (e (.inr i')) c
    rw [h, mul_apply, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp [D]
  · have h_det : d.val.det = g.val.det * (f⁻¹.val).det := by
      change (D g.val f⁻¹.val).det = _
      simp only [D]
      rw [det_submatrix_equiv_self, det_fromBlocks_zero₂₁]
    have h_inv : (f⁻¹.val).det * f.val.det = 1 := by
      rw [← det_mul, f.inv_mul, det_one]
    rw [Units.val_mul, det_mul, h_det]
    linear_combination (k.val.det * g.val.det) * h_inv

lemma exists_mul_eq_invLastRows_iff {f : GL a R} (hf : f ∈ intGL a O) {x : Matrix a n R} :
    (∃ k ∈ intGL n O, f.val * x = invLastRows e k) ↔ ∃ k ∈ intGL n O, x = invLastRows e k := by
  have step (h : GL a R) (hh : h ∈ intGL a O) (z : Matrix a n R)
      (hz : ∃ k ∈ intGL n O, z = invLastRows e k) :
      ∃ k ∈ intGL n O, h.val * z = invLastRows e k := by
    obtain ⟨k, hk, rfl⟩ := hz
    obtain ⟨j, hj, -, h_rows, -⟩ := exists_firstCols_eq_mul e k O 1 (one_mem _) h hh hk
    exact ⟨j, hj, h_rows.symm⟩
  refine ⟨fun h ↦ ?_, step f hf x⟩
  have h' := step f⁻¹ (inv_mem hf) _ h
  rwa [← Matrix.mul_assoc, f.inv_mul, Matrix.one_mul] at h'

lemma exists_mul_eq_firstCols_iff {g : GL b R} (hg : g ∈ intGL b O) :
    (∃ k ∈ intGL n O, y * g.val = firstCols e k) ↔ ∃ k ∈ intGL n O, y = firstCols e k := by
  have step (h : GL b R) (hh : h ∈ intGL b O) (z : Matrix n b R)
      (hz : ∃ k ∈ intGL n O, z = firstCols e k) :
      ∃ k ∈ intGL n O, z * h.val = firstCols e k := by
    obtain ⟨k, hk, rfl⟩ := hz
    obtain ⟨j, hj, h_cols, -⟩ := exists_firstCols_eq_mul e k O h hh 1 (one_mem _) hk
    exact ⟨j, hj, h_cols.symm⟩
  refine ⟨fun h ↦ ?_, step g hg y⟩
  have h' := step g⁻¹ (inv_mem hg) _ h
  rwa [Matrix.mul_assoc, g.mul_inv, Matrix.mul_one] at h'

lemma _root_.New.IsValuationPair.exists_firstCols_iff (hO : IsValuationPair O) :
    (∃ k ∈ intGL n O, y = firstCols e k) ↔ IsPrimitiveMatrix O y := by
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨k, hk, rfl⟩
    exact isPrimitiveMatrix_firstCols e hk
  obtain ⟨k, hk, D, -, hyD, -⟩ := hO.hermite (Embedding.inl.trans e.toEmbedding) y
  replace hyD : y = firstCols e k * D := hyD
  obtain ⟨hD, L, hL, hLD⟩ := (isPrimitiveMatrix_firstCols e hk).mul_iff.1 (hyD ▸ hy)
  let g : GL b R := .mkOfMulEqOne D L (mul_eq_one_comm.1 hLD)
  have hg : g ∈ intGL b O := mem_intGL.2 ⟨hD, hL⟩
  rw [hyD]
  exact (exists_mul_eq_firstCols_iff e hg).2 ⟨k, hk, rfl⟩

end Blocks

/-! ### Lifting along a local homomorphism -/

section Lift

variable {R a b n : Type} [CommRing R] [Fintype n] [DecidableEq n] {F : Type} [CommRing F]
  {O : Subring F} {l m : Type} [Fintype l] [Fintype m]

lemma liftIntegralFn_map_coe (π : O →+* R) (f : Matrix l m R → ℂ) (M : Matrix l m O) :
    liftIntegralFn π f (M.map (↑)) = f (M.map π) :=
  liftIntegralFn_map_subtype π f M

lemma exists_map_coe_eq_of_liftIntegralFn_ne_zero {π : O →+* R} {f : Matrix l m R → ℂ}
    {S : Matrix l m F} (hS : liftIntegralFn π f S ≠ 0) :
    ∃ M : Matrix l m O, M.map (↑) = S ∧ f (M.map π) ≠ 0 := by
  by_cases h : IsIntMatrix O S
  · let M : Matrix l m O := of fun i j ↦ ⟨S i j, h i j⟩
    have hM : M.map (↑) = S := rfl
    exact ⟨M, hM, by rwa [← liftIntegralFn_map_coe π f, hM]⟩
  · exact (hS (liftIntegralFn_of_not_isIntMatrix π f h)).elim

/-- Lift the columns not in `b` arbitrarily; locality makes the lifted matrix invertible. -/
lemma exists_map_coe_eq_firstCols {π : O →+* R} [IsLocalHom π] (hπ : Surjective π)
    {e : b ⊕ a ≃ n} {y : Matrix n b O} {k : GL n R} (hy_map : y.map π = firstCols e k) :
    ∃ j ∈ intGL n O, y.map (↑) = firstCols e j := by
  choose lift hlift using hπ
  let M : Matrix n n O := of fun i c ↦
    Sum.elim (fun q ↦ y i q) (fun q ↦ lift (k.val i (e (.inr q)))) (e.symm c)
  have h_map : π.mapMatrix M = k.val := by
    ext i c
    obtain ⟨s, rfl⟩ := e.surjective c
    rcases s with q | q
    · have h := congrFun₂ hy_map i q
      simpa [M] using h
    · simp [M, hlift]
  obtain ⟨u, hu⟩ : IsUnit M := isUnit_of_mapMatrix π (h_map ▸ k.isUnit)
  refine ⟨GeneralLinearGroup.map O.subtype u, mem_intGL.2 ⟨fun i c ↦ (u.val i c).2,
    fun i c ↦ by rw [← map_inv]; exact ((u⁻¹).val i c).2⟩, ?_⟩
  ext i q
  change (y i q : F) = (u.val i (e (.inl q)) : F)
  rw [hu]
  simp [M]

end Lift

/-! ### The laws of partners -/

namespace AreMatched

variable {R a b n : Type} [CommRing R] [Fintype a] [Fintype b] [Fintype n] [DecidableEq n]

lemma lift_of_reduction {e : b ⊕ a ≃ n} {χ : MulChar R ℂ} {Φ : Matrix a n R → ℂ}
    {Ψ : Matrix n b R → ℂ} {F : Type} [CommRing F] {O : Subring F} (π : O →+* R)
    (hπ_local : IsLocalHom π) (hπ : Surjective π) {χ' : MulChar F ℂ}
    (hχ : ∀ u : O, IsUnit u → χ' u = χ (π u)) (h : AreMatched ⊤ e χ Φ Ψ) :
    AreMatched O e χ' (liftIntegralFn π Φ) (liftIntegralFn π Ψ) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨X, rfl, hΦ⟩ := exists_map_coe_eq_of_liftIntegralFn_ne_zero hx
    obtain ⟨k, -, hk⟩ := (exists_invLastRows_iff_transpose e).1 (h.supp_left (X.map π) hΦ)
    rw [exists_invLastRows_iff_transpose, ← transpose_map]
    exact exists_map_coe_eq_firstCols hπ (by rwa [transpose_map])
  · obtain ⟨Y, rfl, hΨ⟩ := exists_map_coe_eq_of_liftIntegralFn_ne_zero hy
    obtain ⟨k, -, hk⟩ := h.supp_right (Y.map π) hΨ
    exact exists_map_coe_eq_firstCols hπ hk
  · set kO : intGL n O := ⟨k, hk⟩ with hkO
    set m : GL n R := intGL.map π kO with hm
    set K : Matrix n n O := intGL.toMatrix kO with hK
    have hdetK : ((K.det : O) : F) = k.val.det := (O.subtype.map_det K).trans rfl
    have h_unit : IsUnit K.det := by
      have h1 : K * intGL.toMatrix kO⁻¹ = 1 := by
        rw [hK, ← intGL.toMatrix_mul, mul_inv_cancel, intGL.toMatrix_one]
      exact isUnit_det_of_right_inverse h1
    have h_det : χ' k.val.det = χ m.val.det := by
      have h1 : m.val.det = π K.det := (π.map_det K).symm
      rw [h1, ← hdetK, hχ _ h_unit]
    have h_left : liftIntegralFn π Φ (invLastRows e k) = Φ (invLastRows e m) :=
      liftIntegralFn_map_coe π Φ ((intGL.toMatrix kO⁻¹).submatrix (e ∘ Sum.inr) id)
    have h_right : liftIntegralFn π Ψ (firstCols e k) = Ψ (firstCols e m) :=
      liftIntegralFn_map_coe π Ψ (K.submatrix id (e ∘ Sum.inl))
    rw [h_left, h_right, h_det]
    exact h.apply_eq m (mem_intGL.2 ⟨fun _ _ ↦ Subring.mem_top _, fun _ _ ↦ Subring.mem_top _⟩)

variable [DecidableEq a] [DecidableEq b]

variable {O : Subring R} {e : b ⊕ a ≃ n} {χ : MulChar R ℂ} {Φ : Matrix a n R → ℂ}
  {Ψ : Matrix n b R → ℂ}

lemma left_mul (h : AreMatched O e χ Φ Ψ) {g : GL a R} {x : Matrix a n R} (hg : g ∈ intGL a O) :
    χ g.val.det * Φ (g.val * x) = Φ x := by
  by_cases hx : ∃ k ∈ intGL n O, x = invLastRows e k
  · obtain ⟨k, hk, rfl⟩ := hx
    obtain ⟨j, hj, h_cols, h_rows, h_det⟩ :=
      exists_firstCols_eq_mul e k O 1 (one_mem _) g hg hk
    rw [Units.val_one, Matrix.mul_one] at h_cols
    rw [Units.val_one, det_one, mul_one] at h_det
    rw [← h_rows, h.apply_eq j hj, h.apply_eq k hk, h_cols, ← h_det, map_mul]
    ring
  · have h1 : Φ x = 0 := by_contra fun hne ↦ hx (h.supp_left x hne)
    have h2 : Φ (g.val * x) = 0 := by_contra fun hne ↦
      hx ((exists_mul_eq_invLastRows_iff e hg).1 (h.supp_left _ hne))
    rw [h1, h2, mul_zero]

lemma right_mul (h : AreMatched O e χ Φ Ψ) (g : GL b R) (hg : g ∈ intGL b O) (y : Matrix n b R) :
    Ψ (y * g.val) * χ g.val.det = Ψ y := by
  by_cases hy : ∃ k ∈ intGL n O, y = firstCols e k
  · obtain ⟨k, hk, rfl⟩ := hy
    obtain ⟨j, hj, h_cols, h_rows, h_det⟩ :=
      exists_firstCols_eq_mul e k O g hg 1 (one_mem _) hk
    rw [Units.val_one, Matrix.one_mul] at h_rows
    rw [Units.val_one, det_one, mul_one] at h_det
    have h1 := h.apply_eq j hj
    rw [h_rows, h.apply_eq k hk, h_cols, h_det, map_mul, mul_assoc] at h1
    have h_ne : χ k.val.det ≠ 0 := χ.apply_ne_zero_iff.2 (isUnits_det_units k)
    rw [mul_comm]
    exact (mul_left_cancel₀ h_ne h1).symm
  · have h1 : Ψ y = 0 := by_contra fun hne ↦ hy (h.supp_right y hne)
    have h2 : Ψ (y * g.val) = 0 := by_contra fun hne ↦
      hy ((exists_mul_eq_firstCols_iff e hg).1 (h.supp_right _ hne))
    rw [h1, h2, zero_mul]

end AreMatched

end New

end
