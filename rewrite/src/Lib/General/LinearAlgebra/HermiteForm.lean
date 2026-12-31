import Lib.Adelic.Witt.WittTheorem

/-!
# Hermite forms by shears

Matrices over `A` are reduced by invertible matrices with entries in a subring `R`, assuming
`New.IsValuationPair R`. A matrix of `GL_n(R)` is a change of basis of the lattice `Rⁿ`; the
reduction uses only shears `1 + c E_{ij}` which move the coordinates of a chosen set `S` and fix
everything that vanishes on `S`. Columns are made upper triangular one at a time, in order of weight.
Membership in `GL_n(𝒪)` is tested by the volume `v (det g) = 1` (Cramer's rule).
-/

section Hermite

open Matrix Finset ValuationRing

namespace New

variable {A n k : Type*} [CommRing A] {R : Subring A} [Fintype n] [DecidableEq n]

/-- A shear by a ring element of `R` lies in `GL_n(R)`. -/
lemma transvectionGL_mem_intGL {i j : n} {a : A} (hij : i ≠ j) (ha : a ∈ R) :
    transvectionGL hij a ∈ intGL n R := by
  have entries : ∀ c ∈ R, ∀ r s : n, Matrix.transvection i j c r s ∈ R := by
    intro c hc r s
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    refine add_mem ?_ ?_ <;> split_ifs <;> simp [hc, R.one_mem, R.zero_mem]
  exact mem_intGL.2 ⟨fun r s ↦ entries a ha r s, fun r s ↦ entries (-a) (neg_mem ha) r s⟩

/-- Over a valuation ring one of two elements divides the other; take `e = 0` or `e = 1`. -/
lemma isValuationPair_top [IsDomain A] [ValuationRing A] : IsValuationPair (⊤ : Subring A) := by
  intro a b
  have le_of : ∀ g c d : A, a = c * g → b = d * g →
      Submodule.span (⊤ : Subring A) {a} ⊔ Submodule.span (⊤ : Subring A) {b}
        ≤ Submodule.span (⊤ : Subring A) {g} := by
    intro g c d ha hb
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · exact Submodule.mem_span_singleton.2 ⟨⟨c, Subring.mem_top _⟩, ha.symm⟩
    · exact Submodule.mem_span_singleton.2 ⟨⟨d, Subring.mem_top _⟩, hb.symm⟩
  rcases ValuationRing.dvd_total a b with ⟨c, hc⟩ | ⟨c, hc⟩
  · refine ⟨0, by simp, ?_⟩
    have h := le_of a 1 c (one_mul a).symm (by rw [hc, mul_comm])
    simpa using h
  · refine ⟨1, by simp, ?_⟩
    have h := le_of b c 1 (by rw [hc, mul_comm]) (one_mul b).symm
    simpa using h

/-- `W` only mixes the coordinates in `S`: it leaves the coordinates outside `S` alone, and it fixes
every vector that vanishes on `S`. -/
def MovesOnly (S : Finset n) (W : Matrix n n A) : Prop :=
  ∀ w : n → A, (∀ r ∉ S, (W *ᵥ w) r = w r) ∧ ((∀ r ∈ S, w r = 0) → W *ᵥ w = w)

lemma movesOnly_one (S : Finset n) : MovesOnly (A := A) S 1 :=
  fun w ↦ ⟨fun r _ ↦ by rw [one_mulVec], fun _ ↦ one_mulVec w⟩

lemma MovesOnly.mul {S : Finset n} {V W : Matrix n n A} (hV : MovesOnly S V)
    (hW : MovesOnly S W) : MovesOnly S (V * W) := by
  intro w
  rw [← mulVec_mulVec]
  refine ⟨fun r hr ↦ ((hV _).1 r hr).trans ((hW w).1 r hr), fun h ↦ ?_⟩
  rw [(hW w).2 h, (hV w).2 h]

lemma MovesOnly.mono {S T : Finset n} {W : Matrix n n A} (hW : MovesOnly S W) (hST : S ⊆ T) :
    MovesOnly T W :=
  fun w ↦ ⟨fun r hr ↦ (hW w).1 r fun h ↦ hr (hST h), fun h ↦ (hW w).2 fun r hr ↦ h r (hST hr)⟩

lemma transvection_mulVec_apply (i j : n) (c : A) (w : n → A) (r : n) :
    (Matrix.transvection i j c *ᵥ w) r = w r + if r = i then c * w j else 0 := by
  simp only [Matrix.transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec,
    Function.update_apply, Pi.zero_apply]

lemma movesOnly_transvection {S : Finset n} {i j : n} (hi : i ∈ S) (hj : j ∈ S) (c : A) :
    MovesOnly S (Matrix.transvection i j c) := by
  intro w
  refine ⟨fun r hr ↦ ?_, fun h ↦ funext fun r ↦ ?_⟩
  · rw [transvection_mulVec_apply, if_neg fun (e : r = i) ↦ hr (e ▸ hi), add_zero]
  · rw [transvection_mulVec_apply, h j hj, mul_zero, ite_self, add_zero]

/-- Two shears in the plane `(i₀, i)` move the vector `(u i₀, u i)` onto the first axis. -/
lemma IsValuationPair.exists_row_op (hR : IsValuationPair R) {i₀ i : n} (hne : i₀ ≠ i)
    (u : n → A) {S : Finset n} (h₀ : i₀ ∈ S) (h₁ : i ∈ S) :
    ∃ W ∈ intGL n R, (W.val *ᵥ u) i = 0 ∧ MovesOnly S W.val := by
  obtain ⟨e, he, hle⟩ := hR (u i₀) (u i)
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1
    (hle (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (u i₀))))
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1
    (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (u i))))
  rw [Subring.smul_def, smul_eq_mul] at hx hz
  set g : A := u i₀ - (e : A) * (u i₀ - u i) with hg
  set c : A := (e : A) - (e : A) * (x : A) with hc
  have hcR : c ∈ R := sub_mem e.2 (mul_mem e.2 x.2)
  refine ⟨transvectionGL hne.symm (-(z : A)) * transvectionGL hne c,
    mul_mem (transvectionGL_mem_intGL _ (neg_mem z.2)) (transvectionGL_mem_intGL _ hcR), ?_,
    (movesOnly_transvection h₁ h₀ _).mul (movesOnly_transvection h₀ h₁ _)⟩
  have first : u i₀ + c * u i = g := by
    rw [hc, hg]
    rw [hg] at hx
    linear_combination (-(e : A)) * hx + ((x : A) * (u i - u i₀)) * he
  change ((Matrix.transvection i i₀ (-(z : A)) * Matrix.transvection i₀ i c) *ᵥ u) i = 0
  rw [← mulVec_mulVec, transvection_mulVec_apply, if_pos rfl, transvection_mulVec_apply,
    if_neg hne.symm, add_zero, transvection_mulVec_apply, if_pos rfl, first]
  linear_combination -hz

/-- A whole set `t` of coordinates of a vector is swept into the pivot `i₀`. -/
lemma IsValuationPair.exists_clear_col (hR : IsValuationPair R) (u : n → A)
    {i₀ : n} {t : Finset n} (hi₀ : i₀ ∉ t) :
    ∃ W ∈ intGL n R, (∀ i ∈ t, (W.val *ᵥ u) i = 0) ∧ MovesOnly (insert i₀ t) W.val := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp, movesOnly_one _⟩
  | insert i t hi ih =>
    obtain ⟨hne, hi₀'⟩ : i₀ ≠ i ∧ i₀ ∉ t := by simpa using hi₀
    obtain ⟨W, hW, hzero, hmove⟩ := ih hi₀'
    obtain ⟨V, hV, hVzero, hVmove⟩ := hR.exists_row_op hne (W.val *ᵥ u)
      (S := {i₀, i}) (by simp) (by simp)
    have hsub : ({i₀, i} : Finset n) ⊆ insert i₀ (insert i t) := by
      intro r hr
      simp only [mem_insert, mem_singleton] at hr ⊢
      tauto
    refine ⟨V * W, mul_mem hV hW, fun r hr ↦ ?_,
      (hVmove.mono hsub).mul (hmove.mono (insert_subset_insert _ (subset_insert _ _)))⟩
    rw [Units.val_mul, ← mulVec_mulVec]
    rcases mem_insert.1 hr with rfl | hrt
    · exact hVzero
    · have hr_out : r ∉ ({i₀, i} : Finset n) := by
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨ne_of_mem_of_not_mem hrt hi₀', ne_of_mem_of_not_mem hrt hi⟩
      rw [(hVmove _).1 r hr_out, hzero r hrt]

variable [Fintype k]

/-- Hermite form `y = U_ι D`: `U ∈ GL_n(R)`, `D` block triangular for the weight `wt`. -/
lemma IsValuationPair.hermite (hR : IsValuationPair R) (ι : k ↪ n) (y : Matrix n k A)
    (wt : k → ℕ := 0) :
    ∃ᵉ (U ∈ intGL n R) (D : Matrix k k A),
      D.BlockTriangular wt ∧
      y = U.val.submatrix id ι * D ∧
      U⁻¹.val.submatrix ι id * y = D := by
  classical
  -- list the columns by increasing weight
  let e : Fin (Fintype.card k) ≃ k :=
    (Tuple.sort (wt ∘ (Fintype.equivFin k).symm)).trans (Fintype.equivFin k).symm
  have e_mono : Monotone (wt ∘ e) := Tuple.monotone_sort (wt ∘ (Fintype.equivFin k).symm)
  -- the first `p` columns of the list are in echelon form with pivots `ι (e r)`
  have echelon : ∀ p ≤ Fintype.card k, ∃ U ∈ intGL n R, ∀ q : Fin (Fintype.card k),
      (q : ℕ) < p → ∀ i : n, (∀ r ≤ q, i ≠ ι (e r)) → (U.val * y) i (e q) = 0 := by
    intro p
    induction p with
    | zero => exact fun _ ↦ ⟨1, one_mem _, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩
    | succ p ih =>
      intro hp
      obtain ⟨U, hU, hz⟩ := ih (Nat.le_of_succ_le hp)
      let a : Fin (Fintype.card k) := ⟨p, hp⟩
      let t : Finset n := univ.filter fun i ↦ ∀ r ≤ a, i ≠ ι (e r)
      have pivot : ι (e a) ∉ t := by
        simp only [t, mem_filter, mem_univ, true_and]
        exact fun h ↦ h a le_rfl rfl
      obtain ⟨W, hW, hzero, hmove⟩ := hR.exists_clear_col (fun i ↦ (U.val * y) i (e a)) pivot
      have entry : ∀ (i : n) (j : k),
          ((W * U).val * y) i j = (W.val *ᵥ fun s ↦ (U.val * y) s j) i := by
        intro i j
        rw [Units.val_mul, Matrix.mul_assoc]
        rfl
      refine ⟨W * U, mul_mem hW hU, fun q hq i hi ↦ ?_⟩
      rw [entry]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hqp | hqp
      · have vanishes : ∀ s ∈ insert (ι (e a)) t, (U.val * y) s (e q) = 0 := by
          intro s hs
          refine hz q hqp s fun r hr ↦ ?_
          have hra : r < a := lt_of_le_of_lt hr hqp
          rcases mem_insert.1 hs with rfl | hs
          · exact fun h ↦ hra.ne' (e.injective (ι.injective h))
          · exact (mem_filter.1 hs).2 r hra.le
        rw [(hmove _).2 vanishes]
        exact hz q hqp i hi
      · obtain rfl : q = a := Fin.ext hqp
        exact hzero i (mem_filter.2 ⟨mem_univ i, hi⟩)
  obtain ⟨U, hU, hz⟩ := echelon _ le_rfl
  have below : ∀ (i : n) (j : k), (∀ b : k, i = ι b → wt j < wt b) → (U.val * y) i j = 0 := by
    intro i j h
    obtain ⟨q, rfl⟩ := e.surjective j
    refine hz q q.2 i fun r hr heq ↦ ?_
    exact (h (e r) heq).not_ge (e_mono hr)
  refine ⟨U⁻¹, inv_mem hU, (U.val * y).submatrix ι id, ?_, ?_, ?_⟩
  · intro i j hij
    exact below (ι i) j fun b hb ↦ ι.injective hb ▸ hij
  · have rows : ∀ i ∉ univ.map ι, ∀ j : k, (U.val * y) i j = 0 := fun i hi j ↦
      below i j fun b hb ↦ absurd (mem_map.2 ⟨b, mem_univ b, hb.symm⟩) hi
    have back : y = U⁻¹.val * (U.val * y) := by
      rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    ext i j
    conv_lhs => rw [back]
    rw [Matrix.mul_apply, Matrix.mul_apply,
      ← sum_subset (subset_univ (univ.map ι)) fun x _ hx ↦ by rw [rows x hx, mul_zero], sum_map]
    rfl
  · rw [inv_inv]
    rfl

/-- A matrix with a left inverse becomes primitive after a block triangular change of basis: its
Hermite factor `D` is invertible, and `X D⁻¹` consists of columns of an integral basis. -/
lemma IsValuationPair.exists_isPrimitiveMatrix_mul (hR : IsValuationPair R) [DecidableEq k]
    {X : Matrix n k A} (hX : HasLeftInv X) (wt : k → ℕ := 0) :
    ∃ b : GL k A, b.val.BlockTriangular wt ∧ IsPrimitiveMatrix R (X * b.val) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · refine ⟨1, blockTriangular_one, fun i j ↦ ?_, 0, fun i j ↦ R.zero_mem, Subsingleton.elim _ _⟩
    rw [Subsingleton.elim ((X * (1 : GL k A).val) i j) 0]
    exact R.zero_mem
  obtain ⟨L, hL⟩ := hX
  have hinj : Function.Injective X.mulVecLin :=
    Function.LeftInverse.injective (g := fun w ↦ L *ᵥ w) fun w ↦ by simp [hL]
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (card_le_of_injective A X.mulVecLin hinj)
  obtain ⟨U, hU, D, hD, hform, -⟩ := hR.hermite ι X wt
  set Uι : Matrix n k A := U.val.submatrix id ι with hUι
  have left : L * Uι * D = 1 := by rw [Matrix.mul_assoc, ← hform, hL]
  have right : D * (L * Uι) = 1 := mul_eq_one_comm.1 left
  have : Invertible D := ⟨L * Uι, left, right⟩
  have X_eq : X * (L * Uι) = Uι := by
    calc X * (L * Uι) = Uι * D * (L * Uι) := congrArg (· * (L * Uι)) hform
      _ = Uι := by rw [Matrix.mul_assoc, right, Matrix.mul_one]
  have inv_eq : D⁻¹ = L * Uι := inv_eq_left_inv left
  refine ⟨⟨L * Uι, D, left, right⟩, ?_, ?_⟩
  · exact inv_eq ▸ blockTriangular_inv_of_blockTriangular hD
  change IsPrimitiveMatrix R (X * (L * Uι))
  rw [X_eq]
  obtain ⟨hint, hinv⟩ := mem_intGL.1 hU
  refine ⟨fun i j ↦ hint i (ι j), U⁻¹.val.submatrix ι id, fun i j ↦ hinv (ι i) j, ?_⟩
  ext a b
  have h := congrFun₂ U.inv_val (ι a) (ι b)
  simpa [hUι, Matrix.mul_apply, Matrix.one_apply, ι.injective.eq_iff] using h

/-- Transposed form: some `V ∈ GL_n(R)` kills the columns of `M V` outside the image of `ι`. -/
lemma IsValuationPair.exists_mul_clear_cols (hR : IsValuationPair R) (M : Matrix k n A)
    (ι : k ↪ n) :
    ∃ V ∈ intGL n R, ∀ᵉ (a : k) (j ∉ Set.range ι), (M * V.val) a j = 0 := by
  obtain ⟨U, hU, D, -, hform, -⟩ := hR.hermite ι Mᵀ
  have hU' := mem_intGL.1 (inv_mem hU)
  refine ⟨transposeGL U⁻¹, mem_intGL.2 ⟨fun i j ↦ hU'.1 j i, fun i j ↦ hU'.2 j i⟩,
    fun a j hj ↦ ?_⟩
  have hM : ∀ x : n, M a x = ∑ b : k, U.val x (ι b) * D b a := fun x ↦ by
    simpa [Matrix.mul_apply] using congrFun₂ hform x a
  have dual : ∀ b : k, ∑ x : n, (U⁻¹).val j x * U.val x (ι b) = 0 := fun b ↦ by
    have h := congrFun₂ U.inv_val j (ι b)
    rw [Matrix.mul_apply, Matrix.one_apply_ne fun h ↦ hj ⟨b, h.symm⟩] at h
    exact h
  change ∑ x : n, M a x * (U⁻¹).val j x = 0
  simp only [hM, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun b _ ↦ ?_
  calc ∑ x : n, U.val x (ι b) * D b a * (U⁻¹).val j x
      = D b a * ∑ x : n, (U⁻¹).val j x * U.val x (ι b) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ ↦ by ring
    _ = 0 := by rw [dual b, mul_zero]

end New

end Hermite

/-! ## Integral invertible matrices -/

section ValuedMatrix

open Valued WithZero Matrix

/-- Ultrametric bound for the entries of a product. -/
lemma New.v_matrix_mul_le {n F : Type*} [Field F] [Valued F ℤᵐ⁰] [Fintype n] {m l : Type*}
    {A : Matrix m n F} {B : Matrix n l F} {c d : ℤᵐ⁰} (hA : ∀ (a : m) (b : n), v (A a b) ≤ c)
    (hB : ∀ (a : n) (b : l), v (B a b) ≤ d) (a : m) (b : l) :
    v ((A * B) a b) ≤ c * d := by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le v fun x _ ↦ ?_
  rw [map_mul]
  exact mul_le_mul' (hA a x) (hB x b)

/-- `g ∈ GL_n(𝒪)` iff its entries are integral and `det g` is a unit: the inverse is the adjugate
divided by the volume `det g`. -/
lemma New.mem_intGL_iff_det {n F : Type*} [Field F] [Valued F ℤᵐ⁰] [Fintype n] [DecidableEq n]
    {g : GL n F} :
    g ∈ intGL n 𝒪[F] ↔ (∀ a b : n, v (g a b) ≤ 1) ∧ v g.val.det = 1 := by
  have det_le : ∀ M : Matrix n n F, (∀ a b, v (M a b) ≤ 1) → v M.det ≤ 1 := by
    intro M hM
    rw [det_apply']
    refine Valuation.map_sum_le v fun σ _ ↦ ?_
    rw [map_mul, map_prod]
    refine mul_le_one' ?_ (Finset.prod_le_one' fun i _ ↦ hM _ _)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [mem_intGL]
  constructor
  · rintro ⟨hg, hinv⟩
    have h1 : v g.val.det ≤ 1 := det_le _ fun a b ↦ hg a b
    have h2 : v (g⁻¹).val.det ≤ 1 := det_le _ fun a b ↦ hinv a b
    have prod : v g.val.det * v (g⁻¹).val.det = 1 := by
      rw [← map_mul, ← det_mul, g.mul_inv, det_one, map_one]
    refine ⟨fun a b ↦ hg a b, le_antisymm h1 ?_⟩
    calc (1 : ℤᵐ⁰) = v g.val.det * v (g⁻¹).val.det := prod.symm
      _ ≤ v g.val.det * 1 := mul_le_mul' le_rfl h2
      _ = v g.val.det := mul_one _
  · rintro ⟨hg, hdet⟩
    refine ⟨fun a b ↦ hg a b, fun a b ↦ ?_⟩
    change v ((g⁻¹).val a b) ≤ 1
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
      map_mul, map_inv₀, hdet, inv_one, one_mul, adjugate_apply]
    refine det_le _ fun r c ↦ ?_
    rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact hg r c

end ValuedMatrix
