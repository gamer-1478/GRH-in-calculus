import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Lib.Weil.DualPair.Defs
import Lib.Weil.Unramified.HeckeGL

/-!
# Block matrices and block embeddings, entry by entry

For an embedding `u : r ↪ n` the matrix `inclMatrix R u` has the columns `e_{u j}`. Everything is
computed from two entry formulas for `inclMatrix R u * A` (rows inside and outside the image of
`u`) and from them for `diag(g, 1)`.
-/

noncomputable section

/-! ## Extension of independent columns to an invertible matrix -/

section ExtendColumns

open Matrix Submodule Finset

namespace New

variable {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n] (ι : r ↪ n)

lemma inclMatrix_mulVecLin_injective (k : Type*) [Field k] :
    Function.Injective (inclMatrix k ι).mulVecLin := by
  have h_apply (v : r → k) (j : r) : (inclMatrix k ι *ᵥ v) (ι j) = v j := by
    simp [mulVec, dotProduct, inclMatrix, ι.injective.eq_iff]
  intro v w h
  funext j
  rw [← h_apply v j, ← h_apply w j]
  exact congrFun h (ι j)

/-- Put the columns of `b` at the positions `ι j` and a basis of a complement of their span at the
other positions. -/
lemma exists_GL_mul_inclMatrix {k : Type*} [Field k] {b : Matrix n r k}
    (h : Function.Injective b.mulVecLin) :
    ∃ u : GL n k, u.val * inclMatrix k ι = b := by
  classical
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range b.mulVecLin)
  let split : r ⊕ {i // i ∉ Set.range ι} ≃ n :=
    ((Equiv.ofInjective ι ι.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  have h_card : Fintype.card {i // i ∉ Set.range ι} = Module.finrank k C := by
    have h1 := finrank_add_eq_of_isCompl hC
    rw [LinearMap.finrank_range_of_inj h, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card] at h1
    have h2 : Fintype.card n = Fintype.card r + Fintype.card {i // i ∉ Set.range ι} := by
      rw [← Fintype.card_sum]
      exact (Fintype.card_congr split).symm
    omega
  let w : Module.Basis {i // i ∉ Set.range ι} k C :=
    (Module.finBasis k C).reindex (Fintype.equivFinOfCardEq h_card).symm
  let U : Matrix n n k := of fun i x ↦
    Sum.elim (fun j ↦ b i j) (fun c ↦ (w c : n → k) i) (split.symm x)
  have h_split (j : r) : split.symm (ι j) = .inl j := by
    rw [Equiv.symm_apply_eq]
    rfl
  have h_mul (v : n → k) : U *ᵥ v = b *ᵥ (fun j ↦ v (split (.inl j))) +
      ((∑ c, v (split (.inr c)) • w c : C) : n → k) := by
    funext i
    have h_sum : (U *ᵥ v) i = ∑ s, U i (split s) * v (split s) :=
      (Equiv.sum_comp split fun x ↦ U i x * v x).symm
    rw [h_sum, Fintype.sum_sum_type]
    simp [U, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have h_inj : Function.Injective U.mulVec := by
    change Function.Injective U.mulVecLin
    rw [← LinearMap.ker_eq_bot]
    refine LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_
    set y := b *ᵥ (fun j ↦ v (split (.inl j))) with hy
    set z : C := ∑ c, v (split (.inr c)) • w c with hz
    have hyz : y + (z : n → k) = 0 := (h_mul v).symm.trans hv
    have hy_range : y ∈ LinearMap.range b.mulVecLin := ⟨_, rfl⟩
    have hy_C : y ∈ C := by
      rw [eq_neg_of_add_eq_zero_left hyz]
      exact C.neg_mem z.2
    have hy0 : y = 0 := (Submodule.disjoint_def.1 hC.disjoint) y hy_range hy_C
    have hz0 : z = 0 := Subtype.ext (by simpa [hy0] using hyz)
    have h_left : (fun j ↦ v (split (.inl j))) = 0 := h (by simpa using hy0)
    have h_right := Fintype.linearIndependent_iff.1 w.linearIndependent
      (fun c ↦ v (split (.inr c))) (hz.symm.trans hz0)
    funext x
    obtain ⟨s, rfl⟩ := split.surjective x
    rcases s with j | c
    · exact congrFun h_left j
    · exact h_right c
  have h_unit : IsUnit U := mulVec_injective_iff_isUnit.1 h_inj
  refine ⟨h_unit.unit, ?_⟩
  ext i j
  have h_col : (U * inclMatrix k ι) i j = U i (ι j) :=
    congrFun₂ (mul_inclMatrix U ι) i j
  rw [IsUnit.unit_spec, h_col]
  simp [U, h_split]

end New

end ExtendColumns

/-! ## The embedding diag(g, 1), the opposite parabolic and residue data -/

namespace New

open Matrix Set

variable {r n n' R S ι : Type*} [CommRing R] [CommRing S]

lemma map_inclMatrix (f : R →+* S) (u : r → n) [DecidableEq n] :
    (inclMatrix R u).map f = inclMatrix S u := by
  ext i j
  simp [inclMatrix, apply_ite f]

variable {E : Type*} [Field E] [NumberField E]
  {T : Matrix n n' R} [Fintype n] [DecidableEq n]

/-- Multiplying by the transposed inclusion picks the rows `u`. -/
lemma inclMatrix_transpose_mul (u : r ↪ n) :
    (inclMatrix R u)ᵀ * T = T.submatrix u id := by
  ext i j
  have h (k : n) : (inclMatrix R u)ᵀ i k = if u i = k then 1 else 0 := by
    simp [inclMatrix, eq_comm]
  simp [Matrix.mul_apply, h]

@[simp]
lemma inclMatrix_transpose_mul_self [DecidableEq r] (u : r ↪ n) :
    (inclMatrix R u)ᵀ * inclMatrix R u = 1 := by
  rw [inclMatrix_transpose_mul]
  ext i j
  simp [inclMatrix, one_apply, u.injective.eq_iff]

variable [Fintype r]

lemma inclMatrix_transpose_mul_cancel_left [DecidableEq r] (u : r ↪ n) (A : Matrix r n' R) :
    (inclMatrix R u)ᵀ * (inclMatrix R u * A) = A := by
  rw [← Matrix.mul_assoc, inclMatrix_transpose_mul_self, Matrix.one_mul]

omit [Fintype n] in
/-- Rows of `inclMatrix * A` inside the image of `u`. -/
lemma inclMatrix_mul_apply_self (u : r ↪ n) (A : Matrix r n' R) (a : r) (j : n') :
    (inclMatrix R u * A) (u a) j = A a j := by
  have h (k : r) : inclMatrix R u (u a) k = if a = k then 1 else 0 := by
    simp [inclMatrix, u.injective.eq_iff]
  simp [Matrix.mul_apply, h]

omit [Fintype n] in
/-- Rows of `inclMatrix * A` outside the image of `u` vanish. -/
lemma inclMatrix_mul_apply_of_notMem (u : r ↪ n) (A : Matrix r n' R) {i : n} (hi : i ∉ range u)
    (j : n') : (inclMatrix R u * A) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h : inclMatrix R u i k = 0 := by
    exact if_neg fun h ↦ hi ⟨k, h.symm⟩
  rw [h, zero_mul]

open scoped Classical in
/-- The function of finite adelic matrices given by the reductions at the places `w i`. -/
def residueDatum (w : ι → FinPlace E) (f : ((i : ι) → Matrix n' n (ResField (w i))) → ℂ)
    (x : n' × n → 𝔸f E) : ℂ :=
  if ∀ (i : ι) (p : n' × n), x p (w i) ∈ LocInt (w i) then
    f fun i ↦ (vecToMatrix x : Matrix n' n (𝔸f E)).map (residueOrZero ∘ evalAt (w i))
  else 0

/-- `g ↦ diag(g, 1)`, written as `1 + P (g - 1) Pᵀ`. -/
@[local simp]
def extendGL [DecidableEq r] (u : r ↪ n) : GL r R →* GL n R :=
  Units.map
    { toFun g := 1 + inclMatrix R u * (g - 1) * (inclMatrix R u)ᵀ
      map_one' := by simp
      map_mul' g h := by
        set P := inclMatrix R u with hP
        have h_prod (X Y : Matrix r r R) : P * X * Pᵀ * (P * Y * Pᵀ) = P * (X * Y) * Pᵀ := by
          simp only [Matrix.mul_assoc, hP, inclMatrix_transpose_mul_cancel_left]
        have h_gh : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
        rw [h_gh, add_mul (1 : Matrix n n R), one_mul, mul_add (P * (g - 1) * Pᵀ), mul_one,
          h_prod, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
        abel }

@[simp]
lemma extendGL_mul_inclMatrix [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val * inclMatrix R u = inclMatrix R u * g.val := by
  change (1 + inclMatrix R u * (g.val - 1) * (inclMatrix R u)ᵀ) * inclMatrix R u = _
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, inclMatrix_transpose_mul_self,
    Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]

lemma submatrix_extendGL [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val.submatrix u u = g.val := by
  ext a b
  have h := congrFun₂ (extendGL_mul_inclMatrix u g) (u a) b
  rw [inclMatrix_mul_apply_self] at h
  have h_col : ((extendGL u g).val * inclMatrix R u) (u a) b = (extendGL u g).val (u a) (u b) := by
    have h1 := mul_inclMatrix (extendGL u g).val u
    exact congrFun₂ h1 (u a) b
  exact h_col.symm.trans h

lemma extendGL_apply_of_notMem_range [DecidableEq r]
    (u : r ↪ n) (g : GL r R) {i : n} (hi : i ∉ range u) (j : n) :
    extendGL u g i j = (1 : Matrix n n R) i j := by
  change (1 + inclMatrix R u * (g.val - 1) * (inclMatrix R u)ᵀ) i j = _
  rw [Matrix.add_apply, Matrix.mul_assoc, inclMatrix_mul_apply_of_notMem u _ hi, add_zero]

lemma submatrix_extendGL_and_apply_of_notMem_range [DecidableEq r] (u : r ↪ n) (g : GL r R) :
    (extendGL u g).val.submatrix u u = g.val ∧
    ∀ i ∉ range u, ∀ j : n, extendGL u g i j = (1 : Matrix n n R) i j :=
  ⟨submatrix_extendGL u g, fun _ hi ↦ extendGL_apply_of_notMem_range u g hi⟩

lemma extendGL_injective [DecidableEq r]
    (u : r ↪ n) : Function.Injective (extendGL (R := R) u) := fun g h h_eq ↦
  Units.ext <| by
    rw [← submatrix_extendGL u g, ← submatrix_extendGL u h, h_eq]

lemma mem_stabilizer_col_iff {x : GL n R} :
    x ∈ MulAction.stabilizer (GL n R) T.col ↔ x.val * T = T := by
  change (x.val * T)ᵀ = Tᵀ ↔ _
  exact transpose_inj

omit [Fintype n] in
lemma eq_inclMatrix_mul_iff [DecidableEq r] (u : r ↪ n) :
    T = inclMatrix R u * T.submatrix u id ↔ ∀ i ∉ range u, ∀ j : n', T i j = 0 := by
  constructor
  · intro h i hi j
    rw [h, inclMatrix_mul_apply_of_notMem u _ hi]
  · intro h
    ext i j
    by_cases hi : i ∈ range u
    · obtain ⟨a, rfl⟩ := hi
      rw [inclMatrix_mul_apply_self]
      rfl
    · rw [inclMatrix_mul_apply_of_notMem u _ hi, h i hi]

lemma notMem_lt_notMem_iff {α : Type*} {s : Set α} {i j : α} :
    (j ∉ s) < (i ∉ s) ↔ j ∈ s ∧ i ∉ s := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi, hj, lt_iff_le_not_ge, le_Prop_eq]

attribute [local instance] Prop.linearOrder

/-- The block upper triangular group for `range u`: the lower left block vanishes. -/
lemma mem_parabolic_range_iff (u : r ↪ n) {x : GL n R} :
    x ∈ parabolic (· ∉ range u) ↔ ∀ i ∉ range u, ∀ a : r, x.val i (u a) = 0 := by
  refine ⟨fun hx i hi a ↦ hx (notMem_lt_notMem_iff.2 ⟨mem_range_self a, hi⟩), fun hx i j hij ↦ ?_⟩
  obtain ⟨⟨a, rfl⟩, hi⟩ := notMem_lt_notMem_iff.1 hij
  exact hx i hi a

lemma mem_parabolic_iff_mul_inclMatrix [DecidableEq r] (u : r ↪ n) {x : GL n R} :
    x ∈ parabolic (· ∉ range u) ↔
      x.val * inclMatrix R u = inclMatrix R u * ((inclMatrix R u)ᵀ * (x.val * inclMatrix R u)) := by
  have h_entry (i : n) (a : r) : (x.val * inclMatrix R u) i a = x.val i (u a) :=
    congrFun₂ (mul_inclMatrix x.val u) i a
  rw [mem_parabolic_range_iff, inclMatrix_transpose_mul, eq_inclMatrix_mul_iff]
  simp only [h_entry]

/-- The image of the block upper triangular group under `g ↦ (gᵀ)⁻¹`. -/
def rangeParabolic (u : r ↪ n) : Subgroup (GL n R) :=
  (parabolic (· ∉ range u)).map invTransposeGL.toMonoidHom

omit [Fintype r] in
lemma mem_rangeParabolic_iff (u : r ↪ n) {x : GL n R} :
    x ∈ rangeParabolic u ↔ ∀ i : r, ∀ j ∉ range u, x (u i) j = 0 := by
  have h_val : ((invTransposeGL.symm x)⁻¹).val = x.valᵀ :=
    congrArg (fun y : GL n R ↦ y.valᵀ) (inv_inv x)
  rw [rangeParabolic, Subgroup.mem_map_equiv, ← inv_mem_iff, mem_parabolic_range_iff, h_val]
  exact ⟨fun h a j hj ↦ h j hj a, fun h j hj a ↦ h a j hj⟩

lemma submatrix_mul_of_mem_rangeParabolic (u : r ↪ n) {x : GL n R} {f : ι → n'}
    (hx : x ∈ rangeParabolic u) :
    (x.val * T).submatrix u f = x.val.submatrix u u * T.submatrix u f := by
  ext i j
  change ∑ k, x.val (u i) k * T k (f j) = ∑ a, x.val (u i) (u a) * T (u a) (f j)
  rw [← Finset.sum_map Finset.univ u fun k ↦ x.val (u i) k * T k (f j)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
  have hk' : k ∉ range u := fun ⟨a, ha⟩ ↦ hk (Finset.mem_map.2 ⟨a, Finset.mem_univ _, ha⟩)
  rw [(mem_rangeParabolic_iff u).1 hx i k hk', zero_mul]

omit [Fintype r] in
lemma index_rangeParabolic (u : r ↪ n) :
    (rangeParabolic (R := R) u).index = (parabolic (R := R) (· ∉ range u)).index :=
  Subgroup.index_map_equiv _ _

/-- The upper left block is a surjection of the parabolic onto `GL_r` with kernel the stabiliser. -/
lemma index_rangeParabolic_mul_card_GL [DecidableEq r] (u : r ↪ n) :
    (rangeParabolic (R := R) u).index * Nat.card (GL r R) =
      (MulAction.stabilizer (GL n R) (inclMatrix R u).col).index := by
  set P : Subgroup (GL n R) := parabolic (· ∉ range u) with hP
  have h_zero (x : GL n R) (hx : x ∈ P) := (mem_parabolic_range_iff u).1 hx
  have h_block_mul (x y : GL n R) (hy : y ∈ P) : (x * y).val.submatrix u u =
      x.val.submatrix u u * y.val.submatrix u u := by
    ext a b
    change ∑ k, x.val (u a) k * y.val k (u b) = ∑ c, x.val (u a) (u c) * y.val (u c) (u b)
    rw [← Finset.sum_map Finset.univ u fun k ↦ x.val (u a) k * y.val k (u b)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    have hk' : k ∉ range u := fun ⟨c, hc⟩ ↦ hk (Finset.mem_map.2 ⟨c, Finset.mem_univ _, hc⟩)
    rw [h_zero y hy k hk' b, mul_zero]
  have h_one : (1 : Matrix n n R).submatrix u u = 1 := by
    ext a b
    simp [one_apply, u.injective.eq_iff]
  let block : P →* Matrix r r R :=
    { toFun x := (x : GL n R).val.submatrix u u
      map_one' := h_one
      map_mul' x y := h_block_mul x y y.2 }
  have h_onto : Function.Surjective block.toHomUnits := fun g ↦ by
    have hg : extendGL u g ∈ P := by
      refine (mem_parabolic_range_iff u).2 fun i hi a ↦ ?_
      rw [extendGL_apply_of_notMem_range u g hi]
      exact one_apply_ne fun h ↦ hi ⟨a, h.symm⟩
    exact ⟨⟨extendGL u g, hg⟩, Units.ext (submatrix_extendGL u g)⟩
  have h_stab (x : GL n R) : x ∈ MulAction.stabilizer (GL n R) (inclMatrix R u).col ↔
      x ∈ P ∧ x.val.submatrix u u = 1 := by
    have h_entry (i : n) (a : r) : (x.val * inclMatrix R u) i a = x.val i (u a) :=
      congrFun₂ (mul_inclMatrix x.val u) i a
    have h_incl (i : n) (a : r) : inclMatrix R u i a = (1 : Matrix n n R) i (u a) := by
      simp [inclMatrix, one_apply]
    rw [mem_stabilizer_col_iff, hP, mem_parabolic_range_iff]
    constructor
    · intro h
      have h' (i : n) (a : r) : x.val i (u a) = (1 : Matrix n n R) i (u a) := by
        rw [← h_entry, h, h_incl]
      refine ⟨fun i hi a ↦ (h' i a).trans (one_apply_ne fun h ↦ hi ⟨a, h.symm⟩), ?_⟩
      rw [← h_one]
      ext a b
      exact h' (u a) b
    · rintro ⟨h0, h1⟩
      ext i a
      rw [h_entry, h_incl]
      by_cases hi : i ∈ range u
      · obtain ⟨b, rfl⟩ := hi
        exact (congrFun₂ h1 b a).trans (congrFun₂ h_one b a).symm
      · rw [h0 i hi a, one_apply_ne fun h ↦ hi ⟨a, h.symm⟩]
  have h_le : MulAction.stabilizer (GL n R) (inclMatrix R u).col ≤ P :=
    fun x hx ↦ ((h_stab x).1 hx).1
  have h_ker : (MulAction.stabilizer (GL n R) (inclMatrix R u).col).subgroupOf P =
      block.toHomUnits.ker := by
    ext ⟨x, hx⟩
    rw [Subgroup.mem_subgroupOf, h_stab, MonoidHom.mem_ker, Units.ext_iff]
    exact and_iff_right hx
  rw [index_rangeParabolic, ← hP, ← Subgroup.relIndex_mul_index h_le, Subgroup.relIndex, h_ker,
    Subgroup.index_ker, MonoidHom.range_eq_top.2 h_onto, Subgroup.card_top, mul_comm]

/-- The orbit of the coordinate frame is the set of all independent frames. -/
lemma orbit_col_inclMatrix (k : Type*) [Field k] (u : r ↪ n) :
    MulAction.orbit (GL n k) (inclMatrix k u).col = {s : r → n → k | LinearIndependent k s} := by
  ext s
  constructor
  · rintro ⟨g, rfl⟩
    have h : Function.Injective (g.val * inclMatrix k u).mulVec := by
      intro v w hvw
      rw [← mulVec_mulVec, ← mulVec_mulVec] at hvw
      exact inclMatrix_mulVecLin_injective u k
        (mulVec_injective_iff_isUnit.2 g.isUnit hvw)
    exact mulVec_injective_iff.1 h
  · intro hs
    obtain ⟨g, hg⟩ := exists_GL_mul_inclMatrix u (b := (of s)ᵀ) (mulVec_injective_iff.2 hs)
    exact ⟨g, congrArg col hg⟩

variable {k : Type*} [Field k] [Finite k]

lemma index_stabilizer_inclMatrix (u : r ↪ n) :
    (MulAction.stabilizer (GL n k) (inclMatrix k u).col).index =
      ∏ i ∈ Finset.range (Fintype.card r), (Nat.card k ^ Fintype.card n - Nat.card k ^ i) := by
  cases nonempty_fintype k
  have h_le : Fintype.card r ≤ Module.finrank k (n → k) := by
    simpa using Fintype.card_le_of_embedding u
  let relabel : {s : r → n → k // LinearIndependent k s} ≃
      {s : Fin (Fintype.card r) → n → k // LinearIndependent k s} :=
    ((Fintype.equivFin r).arrowCongr (.refl (n → k))).subtypeEquiv fun s ↦
      (linearIndependent_equiv (Fintype.equivFin r).symm).symm
  have h_count : Nat.card {s : r → n → k | LinearIndependent k s} =
      ∏ i : Fin (Fintype.card r), (Fintype.card k ^ Fintype.card n - Fintype.card k ^ (i : ℕ)) := by
    refine (Nat.card_congr relabel).trans ?_
    rw [card_linearIndependent h_le, Module.finrank_fintype_fun_eq_card]
  rw [MulAction.index_stabilizer, orbit_col_inclMatrix, ← Nat.card_coe_set_eq, h_count,
    Nat.card_eq_fintype_card,
    Fin.prod_univ_eq_prod_range fun i ↦ Fintype.card k ^ Fintype.card n - Fintype.card k ^ i]

lemma cast_index_stabilizer_inclMatrix (u : r ↪ n) :
    ((MulAction.stabilizer (GL n k) (inclMatrix k u).col).index : ℂ) =
      Nat.card k ^ (Fintype.card n * Fintype.card r) *
        ∏ i ∈ Finset.Icc (Fintype.card n - Fintype.card r + 1) (Fintype.card n),
          (1 - (Nat.card k : ℂ)⁻¹ ^ i) := by
  rw [index_stabilizer_inclMatrix]
  have h_le : Fintype.card r ≤ Fintype.card n := Fintype.card_le_of_embedding u
  have hq_pos : 0 < Nat.card k := Nat.card_pos
  generalize Nat.card k = q at hq_pos ⊢
  generalize Fintype.card n = N at h_le ⊢
  generalize Fintype.card r = M at h_le ⊢
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq_pos.ne'
  induction M with
  | zero => simp
  | succ M ih =>
    have hM : M ≤ N := by omega
    have h_Icc : Finset.Icc (N - (M + 1) + 1) N = insert (N - M) (Finset.Icc (N - M + 1) N) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h_factor : ((q ^ N - q ^ M : ℕ) : ℂ) = q ^ N * (1 - (q : ℂ)⁻¹ ^ (N - M)) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_right hq_pos hM), inv_pow, pow_sub₀ _ hq hM]
      push_cast
      field_simp
    rw [Finset.prod_range_succ, Nat.cast_mul, ih hM, h_factor, h_Icc,
      Finset.prod_insert (by simp), Nat.mul_succ, pow_add]
    ring

end New

/-! ## The block embedding of unitary groups -/

/-- `a ↦ diag(a, 1)` on unitary groups of sign matrices. -/
@[simps! apply_coe_val]
noncomputable def New.U.inl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (ε : n → ℤˣ) (η : m → ℤˣ) :
    U (signMatrix ε) →* U (signMatrix (Sum.elim ε η)) :=
  (sum (signMatrix_sum ε η)).comp (MonoidHom.inl (U (signMatrix ε)) (U (signMatrix η)))

/-! ## Norms of block diagonal matrices and properness -/

section BlockEmbeddingNorm

open Matrix Norms.L2Operator WithLp

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {ε : n → ℤˣ}
  {ε' : m → ℤˣ}

/-- `‖A v‖² ≤ ‖A‖² ‖v‖²` in coordinates. -/
private lemma sum_sq_mulVec_le (A : Matrix n n ℂ) (v : n → ℂ) :
    ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A (toLp 2 v)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simpa using h

/-- A coordinate inequality bounds the operator norm. -/
private lemma opNorm_le_of_sum_sq (A : Matrix n n ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : n → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖v i‖ ^ 2) : ‖A‖ ≤ C := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun w ↦ ?_
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa using h (ofLp w)

/-- A block diagonal map stretches by the larger of the two block stretches. -/
@[simp]
theorem New.norm_fromBlocks_zero_zero (x : Matrix n n ℂ) (b : Matrix m m ℂ) :
    ‖fromBlocks x 0 0 b‖ = ‖x‖ ⊔ ‖b‖ := by
  set D := fromBlocks x 0 0 b with hD
  have h_split (v : n ⊕ m → ℂ) : ∑ i, ‖(D *ᵥ v) i‖ ^ 2 =
      ∑ i, ‖(x *ᵥ (v ∘ Sum.inl)) i‖ ^ 2 + ∑ i, ‖(b *ᵥ (v ∘ Sum.inr)) i‖ ^ 2 := by
    rw [hD, fromBlocks_mulVec, Fintype.sum_sum_type]
    simp
  refine le_antisymm (opNorm_le_of_sum_sq D (le_sup_of_le_left (norm_nonneg x)) fun v ↦ ?_)
    (sup_le ?_ ?_)
  · rw [h_split, Fintype.sum_sum_type (fun i ↦ ‖v i‖ ^ 2), mul_add]
    refine add_le_add ((sum_sq_mulVec_le x _).trans ?_) ((sum_sq_mulVec_le b _).trans ?_)
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) le_sup_left 2) (by positivity)
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) le_sup_right 2) (by positivity)
  · refine opNorm_le_of_sum_sq x (norm_nonneg _) fun v ↦ ?_
    have h := sum_sq_mulVec_le D (Sum.elim v 0)
    rw [h_split, Fintype.sum_sum_type (fun i ↦ ‖Sum.elim v (0 : m → ℂ) i‖ ^ 2)] at h
    simpa using h
  · refine opNorm_le_of_sum_sq b (norm_nonneg _) fun v ↦ ?_
    have h := sum_sq_mulVec_le D (Sum.elim 0 v)
    rw [h_split, Fintype.sum_sum_type (fun i ↦ ‖Sum.elim (0 : n → ℂ) v i‖ ^ 2)] at h
    simpa using h

/-- Reading the upper left block is a continuous left inverse, up to the closed embedding of the
unitary group in the matrices. -/
@[fun_prop]
theorem New.DiscreteSeries.isProperMap_inl : IsProperMap (U.inl ε ε') := by
  have h_block (g : U (signMatrix ε)) : (U.inl ε ε' g).val.val = fromBlocks g.val.val 0 0 1 := by
    simp
  have h_cont : Continuous (U.inl ε ε') := by
    rw [continuous_U_iff_matrix]
    simp only [h_block]
    fun_prop
  have h_read : Continuous fun h : U (signMatrix (Sum.elim ε ε')) ↦
      h.val.val.submatrix Sum.inl Sum.inl := by fun_prop
  exact isProperMap_of_comp_of_t2 h_cont h_read isClosedEmbedding_U.isProperMap

end BlockEmbeddingNorm

end
