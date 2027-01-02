import Lib.Adelic.Hecke.Basic
import Lib.General.Groups.BesselGroups

/-!
# Integral matrices: elimination, Gelfand's trick and column lattices

`O ⊆ A` is a subring (the model: integral adeles in finite adeles). Lattices are column spans of
explicit matrices; elimination is multiplication by explicit rank-one shears, with pivots patched
along idempotents.
-/

noncomputable section

/-! ## Generalised inverses -/

section GeneralizedInverse

open Matrix

variable {k l m n : Type*} [Field k] [Fintype n] {x : Matrix m n k}

/-- Invert `f` on a complement of its kernel. -/
lemma New.exists_generalized_inverse {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module k M]
    [Module k N] (f : M →ₗ[k] N) :
    ∃ s : N →ₗ[k] M, ∀ x : M, f (s (f x)) = f x := by
  obtain ⟨W, hW⟩ := f.ker.exists_isCompl
  have h_ker : (f ∘ₗ W.subtype).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw ↦ Subtype.ext ?_
    exact (Submodule.disjoint_def.1 hW.disjoint) w.1 hw w.2
  obtain ⟨g, hg⟩ := (f ∘ₗ W.subtype).exists_leftInverse_of_injective h_ker
  refine ⟨W.subtype ∘ₗ g, fun x ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    (show x ∈ f.ker ⊔ W by rw [hW.sup_eq_top]; trivial)
  have hfx : f (a + b) = f b := by rw [map_add, LinearMap.mem_ker.1 ha, zero_add]
  have hgb : g (f b) = ⟨b, hb⟩ := LinearMap.congr_fun hg ⟨b, hb⟩
  rw [hfx, LinearMap.comp_apply, hgb, Submodule.subtype_apply]

lemma New.Filling.exists_mul_eq_of_col_mem_range {y : Matrix m l k}
    (h_col : ∀ b : l, y.col b ∈ x.mulVecLin.range) : ∃ s : Matrix n l k, x * s = y := by
  choose v hv using h_col
  refine ⟨(of v)ᵀ, ?_⟩
  ext i j
  exact congrFun (hv j) i

/-- Columns `e_j - s (x e_j)` lie in the kernel of `x`, hence in the column space of `y`. -/
lemma New.exists_mul_add_mul_eq_one [Fintype l] [Fintype m] [DecidableEq n] {y : Matrix n l k}
    (h_range : x.mulVecLin.ker ≤ y.mulVecLin.range) :
    ∃ (e : Matrix l n k) (b : Matrix n m k), y * e + b * x = 1 := by
  classical
  obtain ⟨s, hs⟩ := exists_generalized_inverse x.mulVecLin
  set b : Matrix n m k := LinearMap.toMatrix' s with hb
  have hbv (w : m → k) : b *ᵥ w = s w := LinearMap.toMatrix'_mulVec s w
  have h_mem (j : n) : (1 - b * x).col j ∈ y.mulVecLin.range := by
    refine h_range ?_
    rw [LinearMap.mem_ker, ← mulVec_single_one, mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub,
      Matrix.mul_one, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hbv]
    exact sub_eq_zero.2 (hs (Pi.single j 1)).symm
  obtain ⟨e, he⟩ := Filling.exists_mul_eq_of_col_mem_range h_mem
  exact ⟨e, b, by rw [he, sub_add_cancel]⟩

end GeneralizedInverse

/-! ## Valuation pairs and cutting along idempotents -/

namespace New

variable {A : Type*} [CommRing A] (R : Subring A) {n : Type*} [Fintype n] [DecidableEq n] {e : A}

/-- Any `a`, `b` are `R`-multiples of `(1 - e) a + e b` for an idempotent `e` of `R`. -/
abbrev IsValuationPair : Prop :=
  ∀ a b : A, ∃ e : R, e.val * e = e ∧ R ∙ a ⊔ R ∙ b ≤ R ∙ (a - e * (a - b))

lemma isValuationPair_valuationSubring {F : Type*} [Field F] (O : ValuationSubring F) :
    IsValuationPair O.toSubring := by
  intro a b
  have h_dvd : (∃ y : O.toSubring, a = y.val * b) ∨ ∃ y : O.toSubring, b = y.val * a := by
    by_cases ha : a = 0
    · exact .inl ⟨0, by simp [ha]⟩
    by_cases hb : b = 0
    · exact .inr ⟨0, by simp [hb]⟩
    rcases O.mem_or_inv_mem (a / b) with h | h
    · exact .inl ⟨⟨_, h⟩, (div_mul_cancel₀ a hb).symm⟩
    · rw [inv_div] at h
      exact .inr ⟨⟨_, h⟩, (div_mul_cancel₀ b ha).symm⟩
  have h_mem (y : O.toSubring) (c : F) : y.val * c ∈ O.toSubring ∙ c :=
    Submodule.mem_span_singleton.2 ⟨y, rfl⟩
  rcases h_dvd with ⟨y, hy⟩ | ⟨y, hy⟩
  · refine ⟨1, by simp, ?_⟩
    rw [OneMemClass.coe_one, one_mul, sub_sub_cancel]
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (hy ▸ h_mem y b)) le_rfl
  · refine ⟨0, by simp, ?_⟩
    rw [ZeroMemClass.coe_zero, zero_mul, sub_zero]
    exact sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).2 (hy ▸ h_mem y a))

lemma IsValuationPair.top : IsValuationPair R → IsValuationPair (⊤ : Subring R) := by
  intro h a b
  obtain ⟨e, he, hle⟩ := h a.val b.val
  rw [sup_le_iff, Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hle
  obtain ⟨⟨c, hc⟩, d, hd⟩ := hle
  refine ⟨⟨e, Subring.mem_top e⟩, Subtype.ext he, sup_le ?_ ?_⟩ <;>
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  · exact ⟨⟨c, Subring.mem_top c⟩, Subtype.ext hc⟩
  · exact ⟨⟨d, Subring.mem_top d⟩, Subtype.ext hd⟩

/-- `g ↦ e g + (1 - e) 1`. -/
def cutGL (he : IsIdempotentElem e) : GL n A →* GL n A :=
  Units.map
    { toFun g := e • g + (1 - e) • 1
      map_one' := by rw [← add_smul, add_sub_cancel, one_smul]
      map_mul' g h := by
        have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
        have h2 : (1 - e) * e = 0 := by rw [mul_comm, h1]
        have h3 : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, h2, sub_zero]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          smul_add, Matrix.one_mul, Matrix.mul_one, he.eq, h1, h2, h3, zero_smul, add_zero,
          zero_add] }

lemma val_mul_cutGL_inv_mul (he : IsIdempotentElem e) (c d : GL n A) :
    (c * cutGL he (c⁻¹ * d)).val = e • d.val + (1 - e) • c.val := by
  change c.val * (e • (c⁻¹.val * d.val) + (1 - e) • 1) = _
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, c.mul_inv,
    Matrix.one_mul, Matrix.mul_one]

open Matrix in
/-- The same patching on the unitary group of the identity form. -/
def U.cutAt (he : IsIdempotentElem e) [StarRing A] (hs : star e = e) :
    U (1 : Matrix n n A) →* U (1 : Matrix n n A) :=
  ((cutGL he).comp (U 1).subtype).codRestrict (U 1) fun g ↦ by
    have hg : g.val.valᴴ * g.val.val = 1 := by
      have h := mem_U.1 g.2
      rwa [Matrix.mul_one] at h
    have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    have h2 : (1 - e) * e = 0 := by rw [mul_comm, h1]
    have h3 : (1 - e) * (1 - e) = 1 - e := by rw [mul_sub, mul_one, h2, sub_zero]
    have hs' : star (1 - e) = 1 - e := by rw [star_sub, star_one, hs]
    refine mem_U.2 ?_
    change (e • g.val.val + (1 - e) • 1)ᴴ * 1 * (e • g.val.val + (1 - e) • 1) = 1
    simp only [Matrix.mul_one, conjTranspose_add, conjTranspose_smul, conjTranspose_one, hs, hs',
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul,
      smul_add, he.eq, h1, h2, h3, hg, zero_smul, add_zero, zero_add]
    rw [← add_smul, add_sub_cancel, one_smul]

end New

/-! ## Elimination over valuation pairs -/

section Smith

open Matrix Submodule Fintype GeneralLinearGroup

lemma New.IsValuationPair.directed_span_pivot {A n : Type*} [CommRing A] {R : Subring A}
    [Fintype n] [DecidableEq n] (hR : IsValuationPair R) (y : Matrix n n A) (p : n) :
    Directed (· ≤ ·) fun c : GL n R × GL n R ↦
      R ∙ ((map R.subtype c.fst).val * y * (map R.subtype c.snd).val) p p := by
  rintro ⟨c, c'⟩ ⟨d, d'⟩
  let V (a : GL n R) : Matrix n n A := (map R.subtype a).val
  obtain ⟨e, he, h_le⟩ := hR ((V c * y * V c') p p) ((V d * y * V d') p p)
  have he' : IsIdempotentElem e := Subtype.ext he
  have h_patch (a b : GL n R) :
      V (a * cutGL he' (a⁻¹ * b)) = e.val • V b + (1 - e.val) • V a := by
    ext i j
    change R.subtype ((a * cutGL he' (a⁻¹ * b)).val i j) = _
    rw [val_mul_cutGL_inv_mul]
    simp [V]
  have h_one : e.val * (1 - e.val) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h_entry : (V (c * cutGL he' (c⁻¹ * d)) * y * V (c' * cutGL he' (c'⁻¹ * d'))) p p =
      (V c * y * V c') p p - e.val * ((V c * y * V c') p p - (V d * y * V d') p p) := by
    rw [h_patch, h_patch]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hee : e.val * e.val - e.val = 0 := by rw [he, sub_self]
    linear_combination
      ((V d * y * V d') p p + (V c * y * V c') p p - (V d * y * V c') p p
        - (V c * y * V d') p p) * hee
  rw [sup_le_iff] at h_le
  refine ⟨(c * cutGL he' (c⁻¹ * d), c' * cutGL he' (c'⁻¹ * d')), ?_, ?_⟩
  · exact h_le.1.trans_eq (congrArg (fun z ↦ R ∙ z) h_entry.symm)
  · exact h_le.2.trans_eq (congrArg (fun z ↦ R ∙ z) h_entry.symm)

/-- A pivot dividing all entries: an upper bound of the pivots obtained by swapping each entry to
the place `(p, p)`. -/
lemma New.IsValuationPair.exists_pivot_dvd {A n : Type*} [CommRing A] {R : Subring A} [Fintype n]
    [DecidableEq n] (hR : IsValuationPair R) (y : Matrix n n A) (p : n) :
    ∃ a b : GL n R, ∀ i j : n, ∃ w : R,
      w * ((map R.subtype a).val * y * (map R.subtype b).val) p p =
        ((map R.subtype a).val * y * (map R.subtype b).val) i j := by
  obtain ⟨c, hc⟩ := (hR.directed_span_pivot y p).finite_le
    fun ij : n × n ↦ (GeneralLinearGroup.swap R p ij.1, GeneralLinearGroup.swap R p ij.2)
  set a := c.1 with ha
  set b := c.2 with hb
  set d : A := ((map R.subtype a).val * y * (map R.subtype b).val) p p with hd
  have h_y (i j : n) : y i j ∈ R ∙ d := by
    have h := (span_singleton_le_iff_mem _ _).1 (hc (i, j))
    rw [GeneralLinearGroup.map_swap, GeneralLinearGroup.map_swap] at h
    simpa [GeneralLinearGroup.swap] using h
  refine ⟨a, b, fun i j ↦ mem_span_singleton.1 ?_⟩
  change _ ∈ R ∙ d
  rw [mul_apply]
  refine sum_mem fun s _ ↦ ?_
  rw [mul_apply, Finset.sum_mul]
  refine sum_mem fun t _ ↦ ?_
  have h : (map R.subtype a).val i t * y t s * (map R.subtype b).val s j =
      (a.val i t * b.val s j) • y t s := by
    change (a.val i t : A) * y t s * (b.val s j : A) = (a.val i t : A) * (b.val s j : A) * y t s
    ring
  rw [h]
  exact smul_mem _ _ (h_y t s)

/-- One elimination step with the shears `1 - c e_pᵀ` and `1 - e_p rᵀ`, which leave the pivot and
the Schur complement. -/
lemma New.exists_eq_mul_diagonal_mul_of_pivot_dvd {A n : Type*} [CommRing A] {R : Subring A}
    [Fintype n] [DecidableEq n] {M : Matrix n n A} {p : n} {w : n → n → R}
    (hw : ∀ i j : n, w i j * M p p = M i j) {k l : GL {i : n // i ≠ p} R} {d : {i : n // i ≠ p} → A}
    (h_block : (M - of fun i : n ↦ w i p • M p).toBlock (· ≠ p) (· ≠ p) =
      (map R.subtype k).val * diagonal d * (map R.subtype l).val) :
    ∃ (lower upper : GL n R) (D : n → A),
      M = (map R.subtype lower).val * diagonal D * (map R.subtype upper).val := by
  classical
  let c : n → R := fun i ↦ if i = p then 0 else w i p
  let r : n → R := fun j ↦ if j = p then 0 else w p j
  have hcp : c p = 0 := if_pos rfl
  have hrp : r p = 0 := if_pos rfl
  -- the two shears and their inverses
  have shear (u v : n → R) (h : v ⬝ᵥ u = 0) : (1 - vecMulVec u v) * (1 + vecMulVec u v) = 1 := by
    have hsq : vecMulVec u v * vecMulVec u v = 0 := by
      rw [vecMulVec_mul_vecMulVec, h, zero_smul, vecMulVec_zero]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hsq, add_zero,
      add_sub_cancel_right]
  have hL := shear c (Pi.single p 1) (by rw [single_one_dotProduct, hcp])
  have hR' := shear (Pi.single p 1) r (by rw [dotProduct_single_one, hrp])
  let L : GL n R := ⟨_, _, hL, mul_eq_one_comm.1 hL⟩
  let Q : GL n R := ⟨_, _, hR', mul_eq_one_comm.1 hR'⟩
  set N : Matrix n n A := (map R.subtype L).val * M * (map R.subtype Q).val with hN
  have hLval : (map R.subtype L).val = 1 - vecMulVec (fun i ↦ (c i : A)) (Pi.single p 1) := by
    ext i j
    change R.subtype ((1 - vecMulVec c (Pi.single p 1) : Matrix n n R) i j) = _
    by_cases hij : i = j <;> by_cases hjp : j = p <;>
      simp [vecMulVec_apply, one_apply, Pi.single_apply, hij, hjp] <;>
      try (split_ifs <;> simp_all)
  have hQval : (map R.subtype Q).val = 1 - vecMulVec (Pi.single p 1) (fun j ↦ (r j : A)) := by
    ext i j
    change R.subtype ((1 - vecMulVec (Pi.single p 1) r : Matrix n n R) i j) = _
    by_cases hij : i = j <;> by_cases hip : i = p <;>
      simp [vecMulVec_apply, one_apply, Pi.single_apply, hij, hip] <;>
      try (split_ifs <;> simp_all)
  have hN_apply (i j : n) :
      N i j = M i j - c i * M p j - (M i p - c i * M p p) * r j := by
    have h_left : (map R.subtype L).val * M = M - vecMulVec (fun i ↦ (c i : A)) (M p) := by
      rw [hLval, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, single_one_vecMul]
      rfl
    rw [hN, h_left, hQval, Matrix.mul_sub, Matrix.mul_one, mul_vecMulVec, mulVec_single_one]
    simp [vecMulVec_apply]
  -- `N` is block diagonal
  let e : {i : n // i = p} ⊕ {i : n // i ≠ p} ≃ n := Equiv.sumCompl (· = p)
  have h_blocks : N.submatrix e e =
      fromBlocks (diagonal fun _ ↦ M p p) 0 0
        ((map R.subtype k).val * diagonal d * (map R.subtype l).val) := by
    rw [← h_block]
    ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩)
    · subst hi hj
      simp [e, hN_apply, hcp, hrp]
    · subst hi
      simp [e, hN_apply, hcp, r, if_neg hj, mul_comm (M i i), hw]
    · subst hj
      simp [e, hN_apply, hrp, c, if_neg hi, hw]
    · have h1 : M i p - (w i p : A) * M p p = 0 := by rw [hw, sub_self]
      simp [e, hN_apply, c, if_neg hi, h1, toBlock_apply, Subring.smul_def]
  -- enlarge `k`, `l` by the identity on the pivot
  have extend (g : GL {i : n // i ≠ p} R) : ∃ G : GL n R, (map R.subtype G).val =
      (fromBlocks 1 0 0 (map R.subtype g).val).submatrix e.symm e.symm := by
    have h (a b : GL {i : n // i ≠ p} R) (hab : a.val * b.val = 1) :
        (fromBlocks (1 : Matrix {i : n // i = p} {i : n // i = p} R) 0 0 a.val).submatrix
            e.symm e.symm * (fromBlocks 1 0 0 b.val).submatrix e.symm e.symm = 1 := by
      rw [submatrix_mul_equiv, fromBlocks_multiply]
      simp [hab]
    refine ⟨⟨_, _, h g g⁻¹ g.mul_inv, h g⁻¹ g g.inv_mul⟩, ?_⟩
    change ((fromBlocks 1 0 0 g.val).submatrix e.symm e.symm).map R.subtype = _
    rw [← submatrix_map, fromBlocks_map, Matrix.map_one _ R.subtype.map_zero R.subtype.map_one]
    simp [GeneralLinearGroup.map, RingHom.mapMatrix_apply]
  obtain ⟨K, hK⟩ := extend k
  obtain ⟨K', hK'⟩ := extend l
  set D : n → A := Sum.elim (fun _ ↦ M p p) d ∘ e.symm with hD
  have h_diag : diagonal D =
      (diagonal (Sum.elim (fun _ : {i : n // i = p} ↦ M p p) d)).submatrix e.symm e.symm := by
    rw [submatrix_diagonal_equiv]
  have hNfac : N = (map R.subtype K).val * diagonal D * (map R.subtype K').val := by
    have h : N = (N.submatrix e e).submatrix e.symm e.symm := by simp
    rw [h, h_blocks, hK, hK', h_diag, submatrix_mul_equiv, submatrix_mul_equiv,
      ← fromBlocks_diagonal, fromBlocks_multiply, fromBlocks_multiply]
    simp
  refine ⟨L⁻¹ * K, K' * Q⁻¹, D, ?_⟩
  have hML : M = (map R.subtype L⁻¹).val * N * (map R.subtype Q⁻¹).val := by
    have h1 : (map R.subtype L⁻¹).val * (map R.subtype L).val = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    have h2 : (map R.subtype Q).val * (map R.subtype Q⁻¹).val = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    rw [hN]
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  conv_lhs => rw [hML, hNfac]
  simp only [map_mul, Units.val_mul, Matrix.mul_assoc]

/-- Smith normal form (without divisibility of the diagonal). -/
lemma New.IsValuationPair.smith_normal_form {A n : Type*} [CommRing A] {R : Subring A} [Fintype n]
    [DecidableEq n] (hR : IsValuationPair R) (y : Matrix n n A) :
    ∃ᵉ (k ∈ intGL n R) (k' ∈ intGL n R) (d : n → A), y = k.val * diagonal d * k'.val := by
  have key : ∃ (k k' : GL n R) (d : n → A),
      y = (map R.subtype k).val * diagonal d * (map R.subtype k').val := by
    induction h : card n generalizing n with
    | zero => exact ⟨1, 1, 0, Matrix.ext fun i ↦ ((card_eq_zero_iff.1 h).false i).elim⟩
    | succ m ih =>
      obtain ⟨p⟩ : Nonempty n := card_pos_iff.1 (by omega)
      obtain ⟨a, b, h_dvd⟩ := hR.exists_pivot_dvd y p
      set M : Matrix n n A := (map R.subtype a).val * y * (map R.subtype b).val with hM
      choose w hw using h_dvd
      obtain ⟨k, l, d, h_block⟩ :=
        ih ((M - of fun i : n ↦ w i p • M p).toBlock (· ≠ p) (· ≠ p)) (by simp [h])
      obtain ⟨lower, upper, D, h_fac⟩ := exists_eq_mul_diagonal_mul_of_pivot_dvd hw h_block
      refine ⟨a⁻¹ * lower, upper * b⁻¹, D, ?_⟩
      have h1 : (map R.subtype a⁻¹).val * (map R.subtype a).val = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      have h2 : (map R.subtype b).val * (map R.subtype b⁻¹).val = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      have h_back : y = (map R.subtype a⁻¹).val * M * (map R.subtype b⁻¹).val := by
        rw [hM]
        simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      conv_lhs => rw [h_back, h_fac]
      simp only [map_mul, Units.val_mul, Matrix.mul_assoc]
  obtain ⟨k, k', d, h⟩ := key
  have h_int (g : GL n R) : map R.subtype g ∈ intGL n R :=
    mem_intGL.2 ⟨fun i j ↦ (g.val i j).2, fun i j ↦ by
      rw [← map_inv]; exact ((g⁻¹).val i j).2⟩
  exact ⟨_, h_int k, _, h_int k', d, h⟩

end Smith

/-! ## The inverse transpose and Gelfand's condition -/

namespace New

open QuotientGroup Matrix Units

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {O : Subring R}

/-- `g ↦ (gᵀ)⁻¹`. -/
noncomputable def invTransposeGL : GL n R ≃* GL n R where
  toFun g := transposeGL g⁻¹
  invFun g := transposeGL g⁻¹
  left_inv g := Units.ext (by
    change (((transposeGL g⁻¹)⁻¹).val)ᵀ = g.val
    change ((g⁻¹⁻¹).val)ᵀᵀ = g.val
    rw [inv_inv, transpose_transpose])
  right_inv g := Units.ext (by
    change ((g⁻¹⁻¹).val)ᵀᵀ = g.val
    rw [inv_inv, transpose_transpose])
  map_mul' g h := Units.ext (by
    change ((g * h)⁻¹.val)ᵀ = (g⁻¹.val)ᵀ * (h⁻¹.val)ᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul])

lemma transposeGL_mem_intGL_iff (k : GL n R) : transposeGL k ∈ intGL n O ↔ k ∈ intGL n O := by
  rw [mem_intGL, mem_intGL]
  exact and_congr ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩ ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

lemma invTransposeGL_apply (g : GL n R) : invTransposeGL g = transposeGL g⁻¹ := rfl

@[simp]
lemma invTransposeGL_mem_intGL (k : GL n R) : invTransposeGL k ∈ intGL n O ↔ k ∈ intGL n O := by
  rw [invTransposeGL_apply, transposeGL_mem_intGL_iff, inv_mem_iff]

/-- With `g = k d l`, the transpose `lᵀ d kᵀ` is `(lᵀ k⁻¹) g (l⁻¹ kᵀ)`. -/
lemma exists_invTransposeGL_inv_eq (hO : IsValuationPair O) (g : GL n R) :
    ∃ k ∈ intGL n O, invTransposeGL g⁻¹ = invTransposeGL k * g * k := by
  obtain ⟨a, ha, b, hb, d, h_smith⟩ := hO.smith_normal_form g.val
  set c : GL n R := b⁻¹ * transposeGL a with hc
  refine ⟨c, mul_mem (inv_mem hb) ((transposeGL_mem_intGL_iff a).2 ha), Units.ext ?_⟩
  have h_left : invTransposeGL c = transposeGL b * a⁻¹ := by
    refine Units.ext ?_
    change (c⁻¹.val)ᵀ = b.valᵀ * a⁻¹.val
    have h : c⁻¹ = (transposeGL a)⁻¹ * b := by rw [hc, _root_.mul_inv_rev, inv_inv]
    rw [h, Units.val_mul, transpose_mul]
    change b.valᵀ * ((a⁻¹.val)ᵀ)ᵀ = _
    rw [transpose_transpose]
  have h_a : a⁻¹.val * g.val = diagonal d * b.val := by
    rw [h_smith, Matrix.mul_assoc, ← Matrix.mul_assoc a⁻¹.val, a.inv_mul, Matrix.one_mul]
  have h_c : b.val * c.val = a.valᵀ := by
    rw [hc, Units.val_mul, ← Matrix.mul_assoc, b.mul_inv, Matrix.one_mul]
    rfl
  have h_T : g.valᵀ = b.valᵀ * (diagonal d * a.valᵀ) := by
    rw [h_smith, transpose_mul, transpose_mul, diagonal_transpose]
  have h_lhs : (invTransposeGL g⁻¹).val = g.valᵀ := by
    change ((g⁻¹⁻¹).val)ᵀ = _
    rw [inv_inv]
  rw [h_lhs, h_left, Units.val_mul, Units.val_mul, Units.val_mul, h_T]
  change _ = b.valᵀ * a⁻¹.val * g.val * c.val
  rw [Matrix.mul_assoc b.valᵀ, h_a, Matrix.mul_assoc b.valᵀ, Matrix.mul_assoc (diagonal d), h_c]

variable {A W W' F : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] [Field F]
  {O : ValuationSubring F} {π : Representation A (GL n F) W} {π' : Representation A (GL n F) W'}
  {f f' : GL n F → A} {v : W}

/-- A bi-invariant function is unchanged by transposition. -/
lemma IsHeckeFunction.apply_invTransposeGL_inv (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (g : GL n F) : f (invTransposeGL g⁻¹) = f g := by
  obtain ⟨k, hk, hg⟩ := exists_invTransposeGL_inv_eq (isValuationPair_valuationSubring O) g
  have hk' := (invTransposeGL_mem_intGL (O := O.toSubring) k).2 hk
  obtain ⟨-, h_inv⟩ := hf
  simp [hg, h_inv, hk, hk', -map_inv]

/-- The inverse transposes of coset representatives of `g` represent the cosets for the adjoint
function `g ↦ σ (f g⁻¹)`; compare the two sums term by term. -/
lemma IsHeckeFunction.heckeFun_adjoint (hf : IsHeckeFunction (intGL n O.toSubring) f) {σ : A →+* A}
    {Z : Type*} [AddCommMonoid Z] [Module A Z] (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v' : W'}
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring))
    (hB : ∀ (g : GL n F) (x : W) (y : W'), B (π g x) (π' g y) = B x y)
    (hv' : v' ∈ levelSpace π' (intGL n O.toSubring)) :
    letI K : Subgroup (GL n F) := intGL n O.toSubring
    IsHeckeFunction K (fun g : GL n F ↦ σ (f g⁻¹)) ∧
      B (heckeFun π K f v) v' = B v (heckeFun π' K (fun g : GL n F ↦ σ (f g⁻¹)) v') := by
  have ⟨h_fin, h_inv⟩ := hf
  set K : Subgroup (GL n F) := intGL n O.toSubring with hK
  set fstar : GL n F → A := fun g ↦ σ (f g⁻¹) with hfstar
  have h_bi : ∀ g, ∀ k ∈ K, ∀ k' ∈ K, fstar (k * g * k') = fstar g := by
    intro g k hk k' hk'
    simp [hfstar, _root_.mul_inv_rev, ← mul_assoc, h_inv, inv_mem hk, inv_mem hk']
  have h_term (g : GL n F) :
      fstar (invTransposeGL g) = σ (f g) ∧ B v (π' (invTransposeGL g) v') = B (π g v) v' := by
    obtain ⟨k, hk, hg⟩ := exists_invTransposeGL_inv_eq (isValuationPair_valuationSubring O) g⁻¹
    rw [inv_inv] at hg
    have hk' : invTransposeGL k ∈ K := (invTransposeGL_mem_intGL k).2 hk
    have h_fix : π' k v' = v' := by simpa using mem_levelSpace.1 hv' ⟨k, hk⟩
    have h_fix' : π (invTransposeGL k)⁻¹ v = v := by simpa using mem_levelSpace.1 hv ⟨_, inv_mem hk'⟩
    refine ⟨?_, ?_⟩
    · have h : (invTransposeGL g)⁻¹ = k⁻¹ * g * (invTransposeGL k)⁻¹ := by
        rw [hg]; group
      change σ (f (invTransposeGL g)⁻¹) = σ (f g)
      rw [h, (h_inv _ _ (inv_mem hk')).1, (h_inv _ _ (inv_mem hk)).2]
    · have h_move (h : GL n F) (x : W) (y : W') : B x (π' h y) = B (π h⁻¹ x) y := by
        have h1 := hB h⁻¹ x (π' h y)
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
        exact h1.symm
      have h_eq : (invTransposeGL g) = invTransposeGL k * g⁻¹ * k := hg
      rw [h_eq, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h_fix, h_move,
        h_fix', h_move, inv_inv]
  obtain ⟨h_star_fin, h_sum⟩ : HasFiniteCosets K fstar ∧
      heckeFun π' K fstar v' = ∑ q ∈ h_fin.toFinset,
        fstar (invTransposeGL q.out) • π' (invTransposeGL q.out) v' :=
    heckeFun_eq_sum_pullback (fun g k ↦ by simpa using h_bi g 1 (one_mem _) k k.2) hv'
      h_fin.toFinset invTransposeGL (fun g _ ↦ ⟨invTransposeGL.symm g, by simp⟩)
      (fun a b ↦ by rw [← map_inv, ← map_mul, hK, invTransposeGL_mem_intGL])
      (by
        intro q hq
        rw [(h_term q.out).1]
        have hfq : f q.out = 0 := by simpa using hq
        rw [hfq, map_zero])
  refine ⟨⟨h_star_fin, fun g k hk ↦ ⟨by simpa using h_bi g 1 (one_mem _) k hk,
    by simpa using h_bi g k hk 1 (one_mem _)⟩⟩, ?_⟩
  rw [h_sum, heckeFun_eq_sum_toFinset h_fin, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, (h_term q.out).1, (h_term q.out).2]

lemma IsHeckeFunction.heckeFun_heckeFun_eq_finsum {K : Subgroup (GL n F)} (hf : IsHeckeFunction K f)
    (hf' : IsHeckeFunction K f') (hv : v ∈ levelSpace π K) :
    heckeFun π K f' (heckeFun π K f v) =
      heckeFun π K (fun x : GL n F ↦ ∑ᶠ q : GL n F ⧸ K, f' q.out * f (q.out⁻¹ * x)) v := by
  have h_fin : (fun x : GL n F ↦ ∑ᶠ q : GL n F ⧸ K, f' q.out * f (q.out⁻¹ * x)) =
      fun x ↦ ∑ q ∈ hf'.1.toFinset, f' q.out * f (q.out⁻¹ * x) := by
    funext x
    refine finsum_eq_sum_of_support_subset _ fun q hq ↦ ?_
    simpa using left_ne_zero_of_mul hq
  rw [h_fin]
  exact heckeFun_heckeFun hf.1 (fun g k ↦ (hf.2 g k k.2).1) hv hf'.1

/-- Gelfand's trick: the convolution of `f'` with `f` at `x` is the convolution of `f` with `f'` at
`x`, via the permutation `q ↦ x b (q.outᵀ)⁻¹` of cosets. -/
lemma IsHeckeFunction.heckeFun_comm (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (hf' : IsHeckeFunction (intGL n O.toSubring) f')
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring)) :
    letI T : (GL n F → A) → Module.End A W := heckeFun π (intGL n O.toSubring)
    T f (T f' v) = T f' (T f v) := by
  set K : Subgroup (GL n F) := intGL n O.toSubring with hK
  rw [hf'.heckeFun_heckeFun_eq_finsum hf hv, hf.heckeFun_heckeFun_eq_finsum hf' hv]
  congr with x
  obtain ⟨b, hb, h_tr⟩ :=
    exists_invTransposeGL_inv_eq (isValuationPair_valuationSubring O) x
  have hb' : invTransposeGL b ∈ K := (invTransposeGL_mem_intGL b).2 hb
  have h_coset (g g' : GL n F) :
      (invTransposeGL g)⁻¹ * invTransposeGL g' ∈ K ↔ g⁻¹ * g' ∈ K := by
    rw [← map_inv, ← map_mul, hK, invTransposeGL_mem_intGL]
  let e : GL n F ⧸ K ≃ GL n F ⧸ K :=
    Quotient.congr (invTransposeGL.toEquiv.trans (.mulLeft (x * b))) fun g g' ↦ by
      rw [leftRel_apply, leftRel_apply, ← h_coset g g']
      change _ ↔ (x * b * invTransposeGL g)⁻¹ * (x * b * invTransposeGL g') ∈ K
      rw [_root_.mul_inv_rev, mul_assoc, _root_.inv_mul_cancel_left]
  have e_mk (g : GL n F) : e ↑g = ↑(x * b * invTransposeGL g) := rfl
  refine .trans (finsum_congr fun q ↦ ?_) (finsum_comp_equiv e)
  obtain ⟨k, hk⟩ : ∃ k : K, (e q).out = x * b * invTransposeGL q.out * k := by
    have h := mk_out_eq_mul K (x * b * invTransposeGL q.out)
    rwa [← e_mk, out_eq'] at h
  have h_left (g : GL n F) (a : GL n F) (ha : a ∈ K) : f (a * g) = f g := (hf.2 g a ha).2
  have h_right (g : GL n F) (a : GL n F) (ha : a ∈ K) : f' (g * a) = f' g := (hf'.2 g a ha).1
  have h_left' (g : GL n F) (a : GL n F) (ha : a ∈ K) : f' (a * g) = f' g := (hf'.2 g a ha).2
  have h1 : f' (x * b * invTransposeGL q.out * k) = f' (q.out⁻¹ * x) := by
    have h : invTransposeGL (q.out⁻¹ * x)⁻¹ = invTransposeGL x⁻¹ * invTransposeGL q.out := by
      rw [_root_.mul_inv_rev, inv_inv, map_mul]
    rw [← hf'.apply_invTransposeGL_inv (q.out⁻¹ * x), h_right _ _ k.2, h, h_tr]
    simp only [mul_assoc]
    rw [h_left' _ _ hb']
  have h2 : f ((x * b * invTransposeGL q.out * k)⁻¹ * x) = f q.out := by
    have h : (x * b * invTransposeGL q.out * k)⁻¹ * x =
        (k : GL n F)⁻¹ * (invTransposeGL q.out)⁻¹ * b⁻¹ := by group
    have h3 : f ((invTransposeGL q.out)⁻¹) = f q.out := by
      rw [← map_inv]
      exact hf.apply_invTransposeGL_inv q.out
    have h4 (g : GL n F) : f (g * b⁻¹) = f g := (hf.2 g b⁻¹ (inv_mem hb)).1
    rw [h, h4, h_left _ _ (inv_mem k.2), h3]
  rw [hk, h1, h2, mul_comm]

end New

/-! ## Lattices over adelic pairs -/

section AdelicRingDefs

open Matrix

namespace New

variable {A : Type*} [CommRing A] (R : Subring A) {l m : Type*} {n : Type*} (M N : Matrix m n A)

/-- The module `Rⁿ` of integral vectors. -/
def intVectors (n : Type*) : Submodule R (n → A) where
  carrier := {v : n → A | ∀ i : n, v i ∈ R}
  add_mem' := fun ha hb i ↦ R.add_mem (ha i) (hb i)
  zero_mem' := fun _ ↦ R.zero_mem
  smul_mem' := fun c _ hv i ↦ R.mul_mem c.2 (hv i)

/-- All entries of `M` lie in `R`. -/
def IsIntMatrix : Prop := ∀ (i : m) (j : n), M i j ∈ R

variable {R M N}

/-- The index of `M ∩ M'` in `M'` (0 if infinite). -/
abbrev submoduleIndex (M M' : Submodule R (m → A)) : ℕ := M.toAddSubgroup.relIndex M'.toAddSubgroup

lemma IsIntMatrix.add (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) : IsIntMatrix R (M + N) :=
  fun i j ↦ R.add_mem (hM i j) (hN i j)

lemma IsIntMatrix.sub (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) : IsIntMatrix R (M - N) :=
  fun i j ↦ R.sub_mem (hM i j) (hN i j)

lemma IsIntMatrix.smul {a : A} (ha : a ∈ R) (hM : IsIntMatrix R M) : IsIntMatrix R (a • M) :=
  fun i j ↦ R.mul_mem ha (hM i j)

lemma IsIntMatrix.transpose (hM : IsIntMatrix R M) : IsIntMatrix R Mᵀ :=
  fun i j ↦ hM j i

lemma IsIntMatrix.one [DecidableEq n] : IsIntMatrix R (1 : Matrix n n A) :=
  fun i j ↦ one_entries_mem i j

lemma Filling.mem_span_unit_iff {g : Aˣ} {x : A} : x ∈ R ∙ g.val ↔ g⁻¹.val * x ∈ R := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    have h : g⁻¹.val * (c • g.val) = c.val := by
      change g⁻¹.val * (c.val * g.val) = c.val
      rw [mul_left_comm, g.inv_mul, mul_one]
    exact h ▸ c.2
  · intro h
    refine ⟨⟨_, h⟩, ?_⟩
    change g⁻¹.val * x * g.val = x
    rw [mul_right_comm, g.inv_mul, one_mul]

variable [Fintype n]

lemma IsIntMatrix.mulVec {v : n → A} (hM : IsIntMatrix R M) (hv : v ∈ intVectors R n) :
    M *ᵥ v ∈ intVectors R m :=
  fun i ↦ R.sum_mem fun j _ ↦ R.mul_mem (hM i j) (hv j)

lemma IsIntMatrix.mul {N : Matrix n l A} (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) :
    IsIntMatrix R (M * N) :=
  fun i j ↦ R.sum_mem fun k _ ↦ R.mul_mem (hM i k) (hN k j)

variable [DecidableEq n] (R M) (g : Aˣ) [StarRing A] [TopologicalSpace A]

/-- The subring `R` is stable under the involution. -/
class IsStarStable : Prop where
  /-- The conjugate of an element of `R` lies in `R`. -/
  star_mem {a : A} : a ∈ R → star a ∈ R

/-- The properties of `Ô ⊂ 𝔸_f` that are used. -/
class IsAdelic (R : outParam (Subring A)) : Prop extends IsStarStable R where
  /-- `R` is open and compact in `A`. -/
  isOpen_isCompact : IsOpen (R : Set A) ∧ IsCompact (R : Set A)
  /-- `R ⊂ A` is a valuation pair. -/
  isValuationPair : IsValuationPair R
  /-- A skew unit and an element of trace 1. -/
  exists_skew_unit : ∃ i ∈ R, ∃ τ ∈ R, -i * i = 1 ∧ star i = -i ∧ τ + star τ = 1
  /-- `-1` is a norm from `R`. -/
  exists_norm_neg_one : ∃ c ∈ R, star c * c = -1

/-- The index in `R` of the `r` with `a r ∈ R` (0 if infinite). -/
def denomIndex (a : A) : ℕ :=
  (R.toAddSubgroup.comap (AddMonoidHom.mulLeft a)).relIndex R.toAddSubgroup

/-- The lattice spanned by the columns of `M`. -/
def colLattice : Submodule R (m → A) := (intVectors R n).map (M.mulVecLin.restrictScalars R)

/-- The vectors that `M` makes integral. -/
def preimageLattice : Submodule R (n → A) := (intVectors R m).comap (M.mulVecLin.restrictScalars R)

/-- The principal congruence subgroup of level `g` of `U J`. -/
def unitaryLevel (J : Matrix n n A) : Subgroup (U J) where
  carrier := {k : U J | k.val ∈ intGL n R ∧ IsIntMatrix R (g⁻¹ • ((k.val : Matrix n n A) - 1))}
  one_mem' := ⟨one_mem _, fun i j ↦ by simp⟩
  mul_mem' {x y} hx hy := by
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    have h : ((x * y).val : Matrix n n A) - 1 =
        (x.val : Matrix n n A) * ((y.val : Matrix n n A) - 1) + ((x.val : Matrix n n A) - 1) := by
      change (x.val : Matrix n n A) * (y.val : Matrix n n A) - 1 = _
      rw [Matrix.mul_sub, Matrix.mul_one]
      abel
    have h1 : IsIntMatrix R ((x.val : Matrix n n A)) := (mem_intGL.1 hx.1).1
    rw [h, smul_add, ← Matrix.mul_smul]
    exact (h1.mul hy.2).add hx.2
  inv_mem' {x} hx := by
    refine ⟨inv_mem hx.1, ?_⟩
    have h : ((x⁻¹).val : Matrix n n A) - 1 =
        -(((x⁻¹).val : Matrix n n A) * ((x.val : Matrix n n A) - 1)) := by
      have h1 : ((x⁻¹).val : Matrix n n A) * (x.val : Matrix n n A) = 1 := x.val.inv_mul
      rw [Matrix.mul_sub, Matrix.mul_one, h1, neg_sub]
    have h2 : IsIntMatrix R (((x⁻¹).val : Matrix n n A)) := (mem_intGL.1 hx.1).2
    rw [h, smul_neg, ← Matrix.mul_smul]
    exact fun i j ↦ R.neg_mem ((h2.mul hx.2) i j)

/-- Hermitian and in `GL_n(R)`. -/
def IsUnimodular (T : Matrix n n A) : Prop := Tᴴ = T ∧ ∃ u ∈ intGL n R, u.val = T

/-- Hermitian and invertible. -/
class Floors.IsHermitianUnit (J : Matrix n n A) : Prop where
  /-- `J` is hermitian. -/
  conjTranspose_eq : Jᴴ = J
  /-- `J` is invertible. -/
  isUnit : IsUnit J

end New

end AdelicRingDefs

namespace New

/-! ## Integral matrices, congruence subgroups of U(J), unimodular forms -/

section UnimodularForms

open Matrix BesselIndex

variable {A l n μ : Type*} [CommRing A] {R : Subring A} {M : Matrix l μ A}
  [Fintype n] [DecidableEq n] {𝔰 : Shape} {k : GL n A}

lemma _root_.Membership.mem.isIntMatrix (hk : k ∈ intGL n R) : IsIntMatrix R k.val :=
  (mem_intGL.1 hk).1

lemma _root_.Membership.mem.isIntMatrix_inv (hk : k ∈ intGL n R) : IsIntMatrix R k⁻¹.val :=
  (mem_intGL.1 hk).2

lemma mulVec_mem_intVectors_iff (hk : k ∈ intGL n R) {w : n → A} :
    k *ᵥ w ∈ intVectors R n ↔ w ∈ intVectors R n := by
  refine ⟨fun hw ↦ ?_, hk.isIntMatrix.mulVec⟩
  have h := hk.isIntMatrix_inv.mulVec hw
  rwa [mulVec_mulVec, k.inv_mul, one_mulVec] at h

variable {u : Aˣ} [StarRing A] {J : Matrix n n A} {T : 𝔰.Form A} {x : U J}

lemma IsIntMatrix.conjTranspose [IsStarStable R] (hM : IsIntMatrix R M) : IsIntMatrix R Mᴴ :=
  fun i j ↦ IsStarStable.star_mem (hM j i)

lemma mem_unitaryLevel_def :
    x ∈ unitaryLevel R u J ↔ x.val ∈ intGL n R ∧
      IsIntMatrix R (u⁻¹ • ((x.val : Matrix n n A) - 1)) := .rfl

lemma conj_mem_unitaryLevel {y : U J} (hy : y ∈ unitaryLevel R 1 J) (hx : x ∈ unitaryLevel R u J) :
    y * x * y⁻¹ ∈ unitaryLevel R u J := by
  obtain ⟨hy_int, -⟩ := mem_unitaryLevel_def.1 hy
  obtain ⟨hx_int, hx_cong⟩ := mem_unitaryLevel_def.1 hx
  refine mem_unitaryLevel_def.2 ⟨mul_mem (mul_mem hy_int hx_int) (inv_mem hy_int), ?_⟩
  have h_one : (y.val : Matrix n n A) * ((y⁻¹).val : Matrix n n A) = 1 := y.val.mul_inv
  have h : (((y * x * y⁻¹).val : GL n A) : Matrix n n A) - 1 =
      (y.val : Matrix n n A) * ((x.val : Matrix n n A) - 1) * ((y⁻¹).val : Matrix n n A) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h_one]
    rfl
  rw [h, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact (hy_int.isIntMatrix.mul hx_cong).mul hy_int.isIntMatrix_inv

lemma mem_besselU {x : T.G} :
    x ∈ T.besselU ↔
      ∀ i j : SplitIndex 𝔰.ϱ 𝔰.MiddleIndex, level j ≤ level i →
        x.val i j =
          (1 : Matrix (SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) (SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) A) i j :=
  .rfl

section

omit [StarRing A]

lemma IsIntMatrix.neg (hM : IsIntMatrix R M) : IsIntMatrix R (-M) :=
  fun i j ↦ R.neg_mem (hM i j)

/-- Block multiplication: the hyperbolic planes swap twice and the middle block is `T T'`. -/
lemma splitGram_mul_splitGram_eq_one {T' : 𝔰.Form A} (h_inv : T * T' = 1) :
    T.splitGram * T'.splitGram = 1 := by
  change fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks T 0 0 0) *
      fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (fromBlocks T' 0 0 0) = 1
  rw [fromBlocks_multiply]
  simp [fromCols_mul_fromRows, fromCols_mul_fromBlocks, fromBlocks_mul_fromRows,
    fromRows_mul_fromCols, fromBlocks_multiply, fromBlocks_add, mul_fromCols, fromRows_mul,
    fromBlocks_one, h_inv]
  rw [← fromBlocks_one]
  congr 1
  ext (i | i | i) (j | j | j) <;> simp [one_apply]

lemma IsIntMatrix.isInt_splitGram (hT : IsIntMatrix R T) : IsIntMatrix R T.splitGram := by
  intro i j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [Shape.Form.splitGram, Floors.hyperbolicGram, one_apply] <;>
    first
      | exact hT _ _
      | (split_ifs <;> simp)

end

lemma unitaryLevel_one : unitaryLevel R 1 J = (intGL n R).subgroupOf (U J) := by
  ext x
  rw [mem_unitaryLevel_def, Subgroup.mem_subgroupOf, inv_one, one_smul]
  exact and_iff_left_of_imp fun hx ↦ hx.isIntMatrix.sub .one

namespace IsUnimodular

lemma isIntMatrix (hJ : IsUnimodular R J) : IsIntMatrix R J := by
  obtain ⟨-, g, hg, rfl⟩ := hJ
  exact hg.isIntMatrix

lemma isUnit_det_and_isIntMatrix_inv (hJ : IsUnimodular R J) :
    IsUnit J.det ∧ IsIntMatrix R J⁻¹ := by
  obtain ⟨-, g, hg, rfl⟩ := hJ
  refine ⟨isUnits_det_units g, ?_⟩
  rw [← coe_units_inv]
  exact hg.isIntMatrix_inv

lemma mem_unitaryLevel [IsStarStable R] (hJ : IsUnimodular R J) (hu : u.val ∈ R)
    (h_cong : IsIntMatrix R (u⁻¹ • ((x.val : Matrix n n A) - 1))) :
    x ∈ unitaryLevel R u J := by
  obtain ⟨hJ_det, hJ_inv⟩ := hJ.isUnit_det_and_isIntMatrix_inv
  have hx_int : IsIntMatrix R (x.val : Matrix n n A) := by
    have h : (x.val : Matrix n n A) = u.val • (u⁻¹ • ((x.val : Matrix n n A) - 1)) + 1 := by
      rw [← Units.smul_def, smul_inv_smul, sub_add_cancel]
    rw [h]
    exact (h_cong.smul hu).add .one
  -- `x⁻¹ = J⁻¹ xᴴ J`
  have h_inv : ((x.val⁻¹ : GL n A) : Matrix n n A) =
      J⁻¹ * ((x.val : Matrix n n A)ᴴ * J) := by
    have h : J * ((x.val⁻¹ : GL n A) : Matrix n n A) = (x.val : Matrix n n A)ᴴ * J :=
      U.form_mul_inv_eq x
    rw [← h, ← Matrix.mul_assoc, nonsing_inv_mul _ hJ_det, Matrix.one_mul]
  refine mem_unitaryLevel_def.2 ⟨mem_intGL.2 ⟨hx_int, ?_⟩, h_cong⟩
  change IsIntMatrix R ((x.val⁻¹ : GL n A) : Matrix n n A)
  rw [h_inv]
  exact hJ_inv.mul (hx_int.conjTranspose.mul hJ.isIntMatrix)

lemma splitGram (hT : IsUnimodular R T) : IsUnimodular R T.splitGram := by
  obtain ⟨hT_herm, g, hg, rfl⟩ := hT
  let g' : GL 𝔰.BesselIndex A :=
    ⟨Shape.Form.splitGram g.val, Shape.Form.splitGram g⁻¹.val,
      splitGram_mul_splitGram_eq_one g.mul_inv, splitGram_mul_splitGram_eq_one g.inv_mul⟩
  have hg' : g' ∈ intGL _ R :=
    mem_intGL.2 ⟨hg.isIntMatrix.isInt_splitGram, hg.isIntMatrix_inv.isInt_splitGram⟩
  refine ⟨?_, g', hg', rfl⟩
  ext i j
  have h (a b) : star (g.val b a) = g.val a b := congrFun₂ hT_herm a b
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp [New.Shape.Form.splitGram, Floors.hyperbolicGram, one_apply, h, apply_ite, eq_comm] <;>
    try (split_ifs <;> simp_all)

end IsUnimodular

end UnimodularForms

/-! ## Functions of integral matrices and column lattices -/

section ColumnLattices

open Matrix

variable {A : Type*} [CommRing A] {R : Subring A} {m n : Type*} [Fintype n] {M : Matrix m n A}

open scoped Classical in
/-- `S ↦ f (π S)` for integral `S`, else `0`. -/
noncomputable def liftIntegralFn {B : Type*} (π : R → B) [Fintype m] :
    (Matrix m n B → ℂ) →ₗ[ℂ] Matrix m n A → ℂ where
  toFun f S :=
    if h : ∀ (i : m) (j : n), S i j ∈ R then f (of fun i j ↦ π ⟨S i j, h i j⟩) else 0
  map_add' f f' := by
    funext S
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

lemma liftIntegralFn_map_subtype {B : Type*} (π : R → B) [Fintype m] (f : Matrix m n B → ℂ)
    (M₀ : Matrix m n R) : liftIntegralFn π f (M₀.map R.subtype) = f (M₀.map π) :=
  dite_eq_left fun i j ↦ (M₀ i j).property

lemma liftIntegralFn_of_not_isIntMatrix {B : Type*} (π : R → B) [Fintype m]
    (f : Matrix m n B → ℂ) (hM : ¬IsIntMatrix R M) : liftIntegralFn π f M = 0 :=
  dite_eq_right hM

lemma isOpen_intVectors [TopologicalSpace A] (hR : IsOpen (R : Set A)) :
    IsOpen (intVectors R n : Set (n → A)) := by
  have h : (intVectors R n : Set (n → A)) = ⋂ i, (fun v : n → A ↦ v i) ⁻¹' R := by
    ext v
    simp [intVectors]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ hR.preimage (continuous_apply i)

lemma colLattice_le {L : Submodule R (m → A)} (h_col : ∀ j : n, M.col j ∈ L) :
    colLattice R M ≤ L := by
  rintro _ ⟨v, hv, rfl⟩
  have h_sum : M *ᵥ v = ∑ j : n, (⟨v j, hv j⟩ : R) • M.col j := by
    funext i
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (M i j) (v j)
  change M *ᵥ v ∈ L
  rw [h_sum]
  exact sum_mem fun j _ ↦ L.smul_mem _ (h_col j)

variable [DecidableEq n]

lemma IsIntMatrix.of_intGL_mul_mul [Fintype m] [DecidableEq m] {a : GL n A} {b : GL m A}
    (ha : a ∈ intGL n R) (hb : b ∈ intGL m R) (h_int : IsIntMatrix R (b.val * M * a.val)) :
    IsIntMatrix R M := by
  have h : M = b⁻¹.val * (b.val * M * a.val) * a⁻¹.val := by
    simp only [Matrix.mul_assoc, a.mul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc, b.inv_mul, Matrix.one_mul]
  rw [h]
  exact (hb.isIntMatrix_inv.mul h_int).mul ha.isIntMatrix_inv

lemma liftIntegralFn_mul {B : Type*} [CommRing B] (π : R →+* B) [Fintype m] [DecidableEq m]
    (f : Matrix m n B → ℂ) (a : GL n R) (b : GL m R) :
    liftIntegralFn π f ((b.map R.subtype).val * M * (a.map R.subtype).val) =
      liftIntegralFn π (fun S : Matrix m n B ↦ f ((b.map π).val * S * (a.map π).val)) M := by
  have h_int_a : GeneralLinearGroup.map R.subtype a ∈ intGL n R :=
    mem_intGL.2 ⟨fun i j ↦ (a.val i j).2, fun i j ↦ by
      rw [← map_inv]; exact ((a⁻¹).val i j).2⟩
  have h_int_b : GeneralLinearGroup.map R.subtype b ∈ intGL m R :=
    mem_intGL.2 ⟨fun i j ↦ (b.val i j).2, fun i j ↦ by
      rw [← map_inv]; exact ((b⁻¹).val i j).2⟩
  by_cases hM : IsIntMatrix R M
  · obtain ⟨M₀, rfl⟩ : ∃ M₀ : Matrix m n R, M = M₀.map R.subtype :=
      ⟨of fun i j ↦ ⟨M i j, hM i j⟩, rfl⟩
    simp only [GeneralLinearGroup.val_map_apply, ← Matrix.map_mul, liftIntegralFn_map_subtype]
  · rw [liftIntegralFn_of_not_isIntMatrix π _ hM, liftIntegralFn_of_not_isIntMatrix π _]
    exact fun h ↦ hM (h.of_intGL_mul_mul h_int_a h_int_b)

omit [Fintype n] in
lemma single_mem_intVectors (j : n) : Pi.single j 1 ∈ intVectors R n := fun i ↦ by
  rw [Pi.single_apply]
  split_ifs
  exacts [R.one_mem, R.zero_mem]

lemma col_mem_colLattice (j : n) : M.col j ∈ colLattice R M :=
  ⟨Pi.single j 1, single_mem_intVectors j, mulVec_single_one M j⟩

end ColumnLattices

end New

/-! ## A duality step for common vectors of two flags -/

section ClimbStep

open Matrix Submodule

/-- If no row vector separates `P X - P' Y` from the span of the free columns, then that difference
lies in the span. -/
lemma New.exists_mulVec_eq_of_annihilator {F ι α : Type*} [Field F] [Fintype ι] [Fintype α]
    (P P' : Matrix ι α F) (s s' : Set α) (X Y : α → F)
    (h_agree : ∀ l : ι → F,
      (∀ b ∈ s, (l ᵥ* P) b = 0) → (∀ b ∈ s', (l ᵥ* P') b = 0) → l ᵥ* P ⬝ᵥ X = l ᵥ* P' ⬝ᵥ Y) :
    ∃ x y : α → F, P *ᵥ x = P' *ᵥ y ∧
      (∀ b : α, b ∉ s → x b = X b) ∧ ∀ b : α, b ∉ s' → y b = Y b := by
  classical
  let W : Submodule F (ι → F) := span F (P.col '' s ∪ P'.col '' s')
  have h_mem : P *ᵥ X - P' *ᵥ Y ∈ W := by
    by_contra h_not
    obtain ⟨φ, hφ, hW⟩ := exists_le_ker_of_notMem h_not
    obtain ⟨l, rfl⟩ := (dotProductEquiv F ι).surjective φ
    have h_col (Q : Matrix ι α F) (b : α) (h : Q.col b ∈ W) : (l ᵥ* Q) b = 0 := hW h
    refine hφ ?_
    have h := h_agree l (fun b hb ↦ h_col P b (subset_span (.inl ⟨b, hb, rfl⟩)))
      (fun b hb ↦ h_col P' b (subset_span (.inr ⟨b, hb, rfl⟩)))
    change l ⬝ᵥ (P *ᵥ X - P' *ᵥ Y) = 0
    rw [dotProduct_sub, dotProduct_mulVec, dotProduct_mulVec, h, sub_self]
  -- a span of chosen columns is the set of images of vectors supported on the chosen indices
  have h_span (Q : Matrix ι α F) (t : Set α) (w : ι → F) (hw : w ∈ span F (Q.col '' t)) :
      ∃ u : α → F, (∀ b ∉ t, u b = 0) ∧ Q *ᵥ u = w := by
    induction hw using span_induction with
    | mem w h =>
      obtain ⟨b, hb, rfl⟩ := h
      exact ⟨Pi.single b 1, fun c hc ↦ Pi.single_eq_of_ne (fun h : c = b ↦ hc (h ▸ hb)) _,
        mulVec_single_one Q b⟩
    | zero => exact ⟨0, fun _ _ ↦ rfl, mulVec_zero Q⟩
    | add _ _ _ _ h1 h2 =>
      obtain ⟨u1, z1, e1⟩ := h1
      obtain ⟨u2, z2, e2⟩ := h2
      exact ⟨u1 + u2, fun b hb ↦ by simp [z1 b hb, z2 b hb], by rw [mulVec_add, e1, e2]⟩
    | smul c _ _ h =>
      obtain ⟨u, z, e⟩ := h
      exact ⟨c • u, fun b hb ↦ by simp [z b hb], by rw [mulVec_smul, e]⟩
  have h_sup : P *ᵥ X - P' *ᵥ Y ∈ span F (P.col '' s) ⊔ span F (P'.col '' s') := by
    rw [← span_union]
    exact h_mem
  obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.1 h_sup
  obtain ⟨u, hu, rfl⟩ := h_span P s a ha
  obtain ⟨u', hu', rfl⟩ := h_span P' s' b hb
  refine ⟨X - u, Y + u', ?_, fun c hc ↦ by simp [hu c hc], fun c hc ↦ by simp [hu' c hc]⟩
  rw [mulVec_sub, mulVec_add]
  linear_combination -hab

end ClimbStep

end
