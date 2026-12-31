import Lib.General.Algebra.FittingIdealsAndLengths

/-!
# A block matrix of relations with small determinant valuation

Model: relations are integer vectors. As `ψ` is onto, the rows of `ψ(t)` can be chosen
independently in one row space `W`; `v(det)` of a basis of `pOⁿ + W` is bounded by the size of the
dual group of solutions mod `p`.
-/

open IsDiscreteValuationRing Matrix Module Submodule Ideal

namespace New.Selmer

variable {O ι A d : Type} [CommRing O] [Fintype ι] [DecidableEq ι] [Ring A] [Algebra O A]
  [Fintype d] [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O) (N : Submodule A (ι → A))

/-- Row `c` of the block row `(ψ(t_1), …, ψ(t_ι))`. -/
def blockRow (c : d) : (ι → A) →ₗ[O] (ι × d → O) where
  toFun t x := ψ (t x.1) c x.2
  map_add' s t := by ext x; simp [Matrix.add_apply]
  map_smul' r t := by ext x; simp [Matrix.smul_apply]

/-- All rows of all `ψ(t)`, `t ∈ N`. -/
def rowSpace : Submodule O (ι × d → O) := ⨆ c : d, (N.restrictScalars O).map (blockRow ψ c)

variable {ψ N}

/-- Multiplying by a matrix unit moves any row to any position, so every vector of the row space is
row `c` of some `ψ(t)` whose other rows vanish. -/
lemma exists_blockRow_eq (hψ : Function.Surjective ψ) (c : d) {v : ι × d → O}
    (hv : v ∈ rowSpace ψ N) :
    ∃ t ∈ N, blockRow ψ c t = v ∧ ∀ c', c' ≠ c → blockRow ψ c' t = 0 := by
  refine Submodule.iSup_induction _ (motive := fun v ↦
    ∃ t ∈ N, blockRow ψ c t = v ∧ ∀ c', c' ≠ c → blockRow ψ c' t = 0) hv
    (fun c₀ w hw ↦ ?_) ⟨0, zero_mem _, map_zero _, fun _ _ ↦ map_zero _⟩ ?_
  · obtain ⟨s, hs, rfl⟩ := Submodule.mem_map.1 hw
    obtain ⟨e, he⟩ := hψ (Matrix.single c c₀ 1)
    refine ⟨e • s, N.smul_mem e hs, ?_, fun c' hc' ↦ ?_⟩
    · funext x
      change ψ (e * s x.1) c x.2 = ψ (s x.1) c₀ x.2
      rw [map_mul, he, single_mul_apply_same, one_mul]
    · funext x
      change ψ (e * s x.1) c' x.2 = 0
      rw [map_mul, he, single_mul_apply_of_ne _ _ _ _ _ hc']
  · rintro _ _ ⟨s, hs, rfl, hs'⟩ ⟨t, ht, rfl, ht'⟩
    exact ⟨s + t, add_mem hs ht, map_add _ _ _, fun c' hc' ↦ by
      rw [map_add, hs' c' hc', ht' c' hc', add_zero]⟩

/-- Any `d` vectors of the row space are together the rows of one `ψ(t)`. -/
lemma exists_forall_blockRow_eq (hψ : Function.Surjective ψ) (v : d → ι × d → O)
    (hv : ∀ c, v c ∈ rowSpace ψ N) : ∃ t ∈ N, ∀ c, blockRow ψ c t = v c := by
  choose t ht h h' using fun c ↦ exists_blockRow_eq hψ c (hv c)
  refine ⟨∑ c, t c, sum_mem fun c _ ↦ ht c, fun c ↦ ?_⟩
  rw [map_sum, Finset.sum_eq_single c (fun c₀ _ h0 ↦ h' c₀ c h0.symm)
    fun hc ↦ absurd (Finset.mem_univ c) hc]
  exact h c

end New.Selmer

/-- If the solutions mod `p` of the relations `ψ(N)` have length `≤ b < v(p)`, some block matrix
`ψ(B)` with rows in `N` has `v(det) ≤ b`. -/
lemma New.Selmer.exists_rows_addVal_det_le {O ι A d : Type} [CommRing O] [New.DVR O] [Fintype ι]
    [DecidableEq ι] [Ring A] [Algebra O A] [Fintype d] [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O)
    (hψ : Function.Surjective ψ) (N : Submodule A (ι → A)) {p : O} (hp : p ≠ 0) {b : ℕ∞}
    (hb : b < addVal O p) {Z : Submodule O (ι → d → New.QuotSpan p)} (hZ : length O Z ≤ b)
    (hZ_mem : ∀ w : ι → d → New.QuotSpan p, (∀ t ∈ N, ∑ j : ι, ψ (t j) • w j = 0) → w ∈ Z) :
    ∃ B : Matrix ι ι A,
      (∀ i : ι, B i ∈ N) ∧ addVal O (Matrix.comp ι ι d d O (B.map ψ)).det ≤ b := by
  let W := New.Selmer.rowSpace ψ N
  let L : Submodule O (ι × d → O) := LinearMap.range (p • (LinearMap.id : (ι × d → O) →ₗ[O] _)) ⊔ W
  obtain ⟨M, S, M_mem, mem_L, det_le⟩ :=
    New.exists_matrix_addVal_det_le_length L hp fun v ↦ mem_sup_left ⟨v, rfl⟩
  -- the dual vectors are solutions of the relations
  have S_le : S ≤ Z.map (LinearEquiv.curry O (New.QuotSpan p) ι d).symm.toLinearMap := by
    refine fun w hw ↦ ⟨fun j l ↦ w (j, l), hZ_mem _ fun s hs ↦ funext fun c ↦ ?_, rfl⟩
    have hrow : New.Selmer.blockRow ψ c s ∈ W :=
      le_iSup (fun c ↦ (N.restrictScalars O).map (New.Selmer.blockRow ψ c)) c
        (mem_map_of_mem hs)
    have h := (mem_L _).1 (mem_sup_right hrow) w hw
    rw [Fintype.sum_prod_type] at h
    rw [Finset.sum_apply]
    exact h
  have det_M : addVal O M.det ≤ b :=
    det_le.trans ((New.length_le_of_le_map _ Z S_le).trans hZ)
  have M_row (k : ι) (c : d) : ∃ u, ∃ w ∈ W, p • u + w = M (k, c) := by
    obtain ⟨y, hy, w, hw, h⟩ := mem_sup.1 (M_mem (k, c))
    obtain ⟨u, rfl⟩ := hy
    exact ⟨u, w, hw, h⟩
  choose u w w_mem M_eq using M_row
  choose t t_mem t_row using fun k ↦
    New.Selmer.exists_forall_blockRow_eq hψ (w k) (w_mem k)
  refine ⟨Matrix.of t, t_mem, ?_⟩
  set ψB : Matrix (ι × d) (ι × d) O := Matrix.comp ι ι d d O ((Matrix.of t).map ψ)
  have entry (k j : ι) (c l : d) : ψB (k, c) (j, l) = w k c (j, l) := by
    rw [← t_row k c]; rfl
  have congr_p : p ∣ ψB.det - M.det := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, map_sub, sub_eq_zero, RingHom.map_det,
      RingHom.map_det]
    congr 1
    ext ⟨k, c⟩ ⟨j, l⟩
    have hp0 : Ideal.Quotient.mk (Ideal.span {p}) p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self p)
    simp [entry, ← M_eq, hp0]
  have h_lt : addVal O M.det < addVal O (ψB.det - M.det) :=
    det_M.trans_lt (hb.trans_le (addVal_le_iff_dvd.2 congr_p))
  rwa [AddValuation.map_eq_of_lt_sub _ h_lt]

namespace New.Selmer

variable {O : Type} [CommRing O] [New.DVR O]

variable (O) in
/-- Fractions modulo integers. -/
abbrev DivisibleQuot : Type := FractionRing O ⧸ (1 : Submodule O (FractionRing O))

/-- `t mod a ↦ t/a mod O`. -/
noncomputable def divQuot (a : O) : QuotSpan a →ₗ[O] DivisibleQuot O :=
  (Ideal.span {a}).liftQ ((1 : Submodule O (FractionRing O)).mkQ ∘ₗ
      LinearMap.toSpanSingleton O (FractionRing O) (algebraMap O (FractionRing O) a)⁻¹)
    (by
      rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.comp_apply]
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exact (Submodule.Quotient.mk_eq_zero _).2 (mem_one.2 ⟨1, by simp [Algebra.smul_def, ha]⟩))

lemma divQuot_mk (a t : O) : divQuot a (Ideal.Quotient.mk _ t) =
    Submodule.Quotient.mk (t • (algebraMap O (FractionRing O) a)⁻¹) := rfl

/-- `t/a` integral means `a ∣ t`. -/
lemma divQuot_injective {a : O} (ha : a ≠ 0) : Function.Injective (divQuot a) := by
  have ha' : algebraMap O (FractionRing O) a ≠ 0 := by simpa using ha
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx ↦ ?_)
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [divQuot_mk, Submodule.Quotient.mk_eq_zero, mem_one] at hx
  obtain ⟨s, hs⟩ := hx
  have h : t = a * s := by
    apply IsFractionRing.injective O (FractionRing O)
    rw [map_mul, hs, Algebra.smul_def, mul_comm (algebraMap O (FractionRing O) t),
      mul_inv_cancel_left₀ ha']
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨s, h⟩)

lemma exists_divQuot_eq {a : O} (ha : a ≠ 0) {y : DivisibleQuot O} (hy : a • y = 0) :
    ∃ x : QuotSpan a, divQuot a x = y := by
  have ha' : algebraMap O (FractionRing O) a ≠ 0 := by simpa using ha
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, mem_one] at hy
  obtain ⟨s, hs⟩ := hy
  have h : s • (algebraMap O (FractionRing O) a)⁻¹ = r := by
    rw [Algebra.smul_def, hs, Algebra.smul_def, mul_comm _ r, mul_inv_cancel_right₀ ha']
  exact ⟨Ideal.Quotient.mk _ s, by rw [divQuot_mk, h]⟩

lemma exists_smul_eq_zero_divisibleQuot (y : DivisibleQuot O) : ∃ d : O, d ≠ 0 ∧ d • y = 0 := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨s, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := O) r
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hd' : algebraMap O (FractionRing O) d ≠ 0 := by simpa using hd0
  refine ⟨d, hd0, (Submodule.Quotient.mk_eq_zero _).2 (mem_one.2 ⟨s, ?_⟩)⟩
  rw [Algebra.smul_def, mul_div_cancel₀ _ hd']

/-- A torsion module not killed by `a` contains a copy of `O/a`: take `z` of exact order `ϖ^m`
with `m > v(a) = n`, and look at `ϖ^{m-n} z`. -/
lemma addVal_le_length_torsionBy {X : Type} [AddCommGroup X] [Module O X] {a : O}
    (hX : ∀ z : X, ∃ a' : O, a' ≠ 0 ∧ a' • z = 0) (h_ne : torsionBy O X a ≠ ⊤) :
    addVal O a ≤ length O (torsionBy O X a) := by
  classical
  have ha : a ≠ 0 := by
    rintro rfl
    exact h_ne (eq_top_iff.2 fun z _ ↦ by simp)
  obtain ⟨z, hz⟩ : ∃ z : X, a • z ≠ 0 := by
    by_contra h
    push Not at h
    exact h_ne (eq_top_iff.2 fun z _ ↦ (mem_torsionBy_iff a z).2 (h z))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, ε, hε⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  have unit_kill (u : Oˣ) (k : ℕ) (w : X) : ((u : O) * ϖ ^ k) • w = 0 ↔ ϖ ^ k • w = 0 := by
    rw [mul_smul]; exact u.isUnit.smul_eq_zero
  have ex : ∃ m, ϖ ^ m • z = 0 := by
    obtain ⟨c, hc, hcz⟩ := hX z
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
    exact ⟨m, (unit_kill u m z).1 hcz⟩
  set m := Nat.find ex with hm
  have hmz : ϖ ^ m • z = 0 := Nat.find_spec ex
  have hnm : n < m := by
    by_contra h
    refine hz ?_
    rw [hε, unit_kill, ← Nat.sub_add_cancel (not_lt.1 h), pow_add, mul_smul, hmz, smul_zero]
  set y := ϖ ^ (m - n) • z with hy
  have hay : a • y = 0 := by
    rw [hε, unit_kill, hy, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hnm.le, hmz]
  let f : O →ₗ[O] torsionBy O X a :=
    LinearMap.toSpanSingleton O _ ⟨y, (mem_torsionBy_iff a y).2 hay⟩
  have hker : LinearMap.ker f = Ideal.span {a} := by
    ext t
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
    have h0 : f t = 0 ↔ t • y = 0 := by simp [f, Subtype.ext_iff]
    rw [h0]
    constructor
    swap
    · rintro ⟨s, rfl⟩
      rw [mul_comm, mul_smul, hay, smul_zero]
    intro hty
    rcases eq_or_ne t 0 with rfl | ht
    · exact dvd_zero a
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hϖ
    have hnk : n ≤ k := by
      by_contra hk
      rw [unit_kill, hy, ← mul_smul, ← pow_add] at hty
      exact Nat.find_min ex (show k + (m - n) < m by omega) hty
    rw [hε]
    exact mul_dvd_mul (Units.coe_dvd.2 (u.isUnit_units_mul _ |>.2 isUnit_one))
      (pow_dvd_pow ϖ hnk)
  rw [← New.length_quot_span_eq_addVal]
  exact length_le_of_injective ((Ideal.span {a}).liftQ f hker.ge)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ f hker.symm))

lemma exists_rows_addVal_det_le_of_divisible {ι A d : Type} [Fintype ι] [DecidableEq ι] [Ring A]
    [Algebra O A] [Fintype d] [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O)
    (hψ : Function.Surjective ψ) (N : Submodule A (ι → A)) {b : ℕ}
    {Z : Submodule O (ι → d → DivisibleQuot O)} (hZ : length O Z ≤ b)
    (hZ_mem : ∀ w : ι → d → DivisibleQuot O, (∀ t ∈ N, ∑ j : ι, ψ (t j) • w j = 0) → w ∈ Z) :
    ∃ B : Matrix ι ι A,
      (∀ i : ι, B i ∈ N) ∧ addVal O (Matrix.comp ι ι d d O (B.map ψ)).det ≤ b := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hp : ϖ ^ (b + 1) ≠ 0 := pow_ne_zero _ hϖ.ne_zero
  have hb : (b : ℕ∞) < addVal O (ϖ ^ (b + 1)) := by simp [hϖ, ENat.lt_natCast_add_one_iff]
  -- solutions mod `ϖ^{b+1}` are solutions in `K/O` after dividing by `ϖ^{b+1}`
  let E : (ι → d → QuotSpan (ϖ ^ (b + 1))) →ₗ[O] (ι → d → DivisibleQuot O) :=
    ((divQuot (ϖ ^ (b + 1))).compLeft d).compLeft ι
  have hE : Function.Injective E := fun x y h ↦ funext fun j ↦ funext fun l ↦
    divQuot_injective hp (congrFun (congrFun h j) l)
  have hlen : length O (Z.comap E) ≤ length O Z :=
    length_le_of_injective (E.restrict fun _ hw ↦ hw) fun _ _ h ↦
      Subtype.ext (hE (congrArg Subtype.val h))
  refine exists_rows_addVal_det_le ψ hψ N hp hb (hlen.trans hZ) fun w hw ↦
    hZ_mem (E w) fun t ht ↦ ?_
  have comm : ∑ j : ι, ψ (t j) • E w j =
      (divQuot (ϖ ^ (b + 1))).compLeft d (∑ j : ι, ψ (t j) • w j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ funext fun l ↦ ?_
    simp [E, Matrix.smul_def', Matrix.mulVec, dotProduct, map_sum, map_smul]
  rw [comm, hw t ht, map_zero]

end New.Selmer
