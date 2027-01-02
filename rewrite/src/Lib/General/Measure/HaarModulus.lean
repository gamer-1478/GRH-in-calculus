import Lib.General.LinearAlgebra.IntegralLattices

/-!
# The change-of-variables factor `|det g|` and indices of lattices

`distribHaarChar A g` is the factor by which `g` scales volume. It is computed by counting cosets:
`vol K = [K : H ∩ K] · vol (H ∩ K)`. Hence for a compact open subring `O` and `a ∈ O`,
`1/|a| = #(O/aO)` (counting residues), for diagonal matrices the factors multiply coordinate by
coordinate, and Smith normal form gives `|det g|` in general.
-/

/-! ## Units along non-unital ring maps and bases from spanning sets -/

section NonUnitalUnits

/-- `x ↦ 1 + f (x - 1)` on units, from `(1 + f a)(1 + f b) = 1 + f (a + b + ab)`. -/
def New.unitsMapNonUnital {K R : Type*} [Ring K] [Ring R] (f : K →ₙ+* R) : Kˣ →* Rˣ :=
  have h_mul (x y : K) : (1 + f (x - 1)) * (1 + f (y - 1)) = 1 + f (x * y - 1) := by
    have h : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by noncomm_ring
    rw [h, map_add, map_add, map_mul]
    noncomm_ring
  have h_one : 1 + f (1 - 1) = 1 := by rw [sub_self, map_zero, add_zero]
  { toFun := fun u ↦
      { val := 1 + f (u.val - 1)
        inv := 1 + f (u.inv - 1)
        val_inv := by rw [h_mul, u.val_inv, h_one]
        inv_val := by rw [h_mul, u.inv_val, h_one] }
    map_one' := Units.ext h_one
    map_mul' := fun x y ↦ Units.ext (h_mul x.val y.val).symm }

@[simp]
lemma New.unitsMapNonUnital_apply_val {K R : Type*} [Ring K] [Ring R] (f : K →ₙ+* R) (u : Kˣ) :
    (New.unitsMapNonUnital f u : R) = 1 + f ((u : K) - 1) := rfl

open Matrix Module Submodule

/-- A spanning set of `Kⁿ` contains the columns of an invertible matrix. -/
lemma New.exists_GL_col_mem_of_span {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (s : Set (n → K)) (h_span : ⊤ ≤ span K s) :
    ∃ U : GL n K, ∀ i : n, U.val.col i ∈ s := by
  obtain ⟨t, hts, h_eq, h_ind⟩ := exists_linearIndependent K s
  let b : Basis t K (n → K) := Basis.mk h_ind (by rw [Subtype.range_coe, h_eq]; exact h_span)
  let e : t ≃ n := b.indexEquiv (Pi.basisFun K n)
  let M : Matrix n n K := Matrix.of fun i j ↦ (e.symm j : n → K) i
  have h_col : LinearIndependent K M.col := h_ind.comp e.symm e.symm.injective
  have h_unit : IsUnit M := linearIndependent_cols_iff_isUnit.1 h_col
  exact ⟨h_unit.unit, fun i ↦ hts (e.symm i).2⟩

end NonUnitalUnits

/-! ## Pushforwards and the modulus of a matrix -/

section HaarModulus

open MeasureTheory Measure Set Pointwise ENNReal Function AddSubgroup

namespace New

section Invariant

variable {Z G : Type _} [Group Z] [MeasurableSpace Z] [MeasurableMul Z]

/-- A set whose right translate fits into `K` has volume at most that of `K`. -/
@[to_additive]
lemma measure_le_of_div_mem {ζ : Measure Z} [IsMulRightInvariant ζ] {E K : Set Z}
    (h_transl : ∀ y ∈ E, ∃ g : Z, ∀ z ∈ E, z / g ∈ K) : ζ E ≤ ζ K := by
  by_cases hE : E.Nonempty
  · obtain ⟨y, hy⟩ := hE
    obtain ⟨g, hg⟩ := h_transl y hy
    exact (measure_mono (show E ⊆ (fun z : Z ↦ z / g) ⁻¹' K from hg)).trans
      ((measurePreserving_div_right ζ g).measure_preimage_le K)
  · rw [not_nonempty_iff_eq_empty.1 hE, measure_empty]
    exact bot_le

variable [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- Every element of `G` has a lift whose translations preserve `O`. -/
@[to_additive HasAddStableLifts /-- Every element of `G` has a lift whose translations preserve
`O`. -/]
def HasStableLifts (π : Z →* G) (O : Set Z) : Prop :=
  ∀ h : G, ∃ g : Z, π g = h ∧ (∀ x : Z, g * x ∈ O ↔ x ∈ O) ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O

@[to_additive]
lemma map_restrict_apply_preimage_mul_mul (μ : Measure Z) [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] {π : Z →* G} (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O)
    (h_lift : HasStableLifts π O) (a b : G) {S : Set G} (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ a * x * b) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by
  obtain ⟨g, hg, h_left, -⟩ := h_lift a
  obtain ⟨g', hg', -, h_right⟩ := h_lift b
  have h_meas : MeasurableSet ((fun x : G ↦ a * x * b) ⁻¹' S) :=
    hS.preimage ((measurable_const_mul a).mul_const b)
  rw [map_apply hπ h_meas, restrict_apply (h_meas.preimage hπ)]
  have h_set : π ⁻¹' ((fun x : G ↦ a * x * b) ⁻¹' S) ∩ O
      = (fun z ↦ g * z) ⁻¹' ((fun z ↦ z * g') ⁻¹' (π ⁻¹' S ∩ O)) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, map_mul, hg, hg', h_right, h_left]
  rw [h_set, measure_preimage_mul, measure_preimage_mul_right]

@[to_additive]
lemma isMulLeftInvariant_map_restrict (μ : Measure Z) [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] {π : Z →* G} (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O)
    (h_lift : HasStableLifts π O) : ((μ.restrict O).map π).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).1 fun a S hS ↦ ?_
  have h := map_restrict_apply_preimage_mul_mul μ hπ hO h_lift a 1 hS
  simp only [mul_one] at h
  rw [h, map_apply hπ hS, restrict_apply (hS.preimage hπ)]

variable [MeasurableInv G]

/-- `η(K) · π_*μ|_O = μ(π⁻¹K ∩ O) · η⁻¹`, by computing
`∫∫ f(y⁻¹) 1_K(z y) dη(y) dπ_*μ(z)` in two orders. -/
@[to_additive measure_smul_map_restrict_eq_smul_neg]
lemma measure_smul_map_restrict_eq_smul_inv (μ : Measure Z) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
    (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O) (h_lift : HasStableLifts π O)
    {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv := by
  set ν : Measure G := (μ.restrict O).map π with hν
  have h_inv : ν.IsMulLeftInvariant := isMulLeftInvariant_map_restrict μ hπ hO h_lift
  have h_sf : SFinite ν := by rw [hν]; infer_instance
  have h_const (y : G) : ν ((fun z : G ↦ z * y) ⁻¹' K) = μ (π ⁻¹' K ∩ O) := by
    have h := map_restrict_apply_preimage_mul_mul μ hπ hO h_lift 1 y hK
    simpa only [one_mul] using h
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul, Measure.inv,
    lintegral_map hf measurable_inv]
  set ind : G → ℝ≥0∞ := K.indicator fun _ ↦ 1 with h_ind
  have hind : Measurable ind := measurable_const.indicator hK
  have h_row (y : G) : ∫⁻ z, ind (z * y) ∂ν = μ (π ⁻¹' K ∩ O) := by
    have h : (fun z ↦ ind (z * y)) = ((fun z : G ↦ z * y) ⁻¹' K).indicator fun _ ↦ 1 := rfl
    rw [h, lintegral_indicator_const (hK.preimage (measurable_mul_const y)), one_mul, h_const]
  have h_col (z : G) : ∫⁻ y, f y⁻¹ * ind (z * y) ∂η = ∫⁻ y, f (y⁻¹ * z) * ind y ∂η := by
    have h := lintegral_mul_left_eq_self (μ := η) (fun y ↦ f (y⁻¹ * z) * ind y) z
    simpa only [mul_inv_rev, inv_mul_cancel_right] using h
  have h_F : Measurable fun w : G × G ↦ f w.1⁻¹ * ind (w.2 * w.1) :=
    (hf.comp measurable_fst.inv).mul (hind.comp (measurable_snd.mul measurable_fst))
  have h_H : Measurable fun w : G × G ↦ f (w.2⁻¹ * w.1) * ind w.2 :=
    (hf.comp (measurable_snd.inv.mul measurable_fst)).mul (hind.comp measurable_snd)
  symm
  calc μ (π ⁻¹' K ∩ O) * ∫⁻ y, f y⁻¹ ∂η
      = ∫⁻ y, ∫⁻ z, f y⁻¹ * ind (z * y) ∂ν ∂η := by
        rw [← lintegral_const_mul _ (f := fun y : G ↦ f y⁻¹) (hf.comp measurable_inv)]
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_const_mul _ (f := fun z : G ↦ ind (z * y)) (hind.comp (measurable_mul_const y)),
          h_row, mul_comm]
    _ = ∫⁻ z, ∫⁻ y, f y⁻¹ * ind (z * y) ∂η ∂ν := lintegral_lintegral_swap h_F.aemeasurable
    _ = ∫⁻ z, ∫⁻ y, f (y⁻¹ * z) * ind y ∂η ∂ν := lintegral_congr h_col
    _ = ∫⁻ y, ∫⁻ z, f (y⁻¹ * z) * ind y ∂ν ∂η := lintegral_lintegral_swap h_H.aemeasurable
    _ = ∫⁻ y, (∫⁻ z, f z ∂ν) * ind y ∂η := by
        refine lintegral_congr fun y ↦ ?_
        rw [lintegral_mul_const _ (by fun_prop : Measurable fun z ↦ f (y⁻¹ * z)),
          lintegral_mul_left_eq_self f y⁻¹]
    _ = η K * ∫⁻ z, f z ∂ν := by
        rw [lintegral_const_mul _ hind, h_ind, lintegral_indicator_const hK, one_mul, mul_comm]

@[to_additive isAddLeftInvariant_measure_smul_neg]
lemma isMulLeftInvariant_measure_smul_inv (μ : Measure Z) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
    (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O) (h_lift : HasStableLifts π O)
    {K : Set G} (hK : MeasurableSet K) :
    (μ (π ⁻¹' K ∩ O) • η.inv).IsMulLeftInvariant := by
  have h_inv := isMulLeftInvariant_map_restrict μ hπ hO h_lift
  rw [← measure_smul_map_restrict_eq_smul_inv μ η hπ hO h_lift hK]
  infer_instance

@[to_additive]
lemma map_restrict_haar_eq (μ : Measure Z) [SFinite μ] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
    (hπ : Measurable π) {O : Set Z} (hO : MeasurableSet O) (h_lift : HasStableLifts π O)
    {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv ∧
      (μ (π ⁻¹' K ∩ O) • η.inv).IsMulLeftInvariant :=
  ⟨measure_smul_map_restrict_eq_smul_inv μ η hπ hO h_lift hK,
    isMulLeftInvariant_measure_smul_inv μ η hπ hO h_lift hK⟩

end Invariant

/-! ### Counting cosets -/

/-- `vol K = [K : H ∩ K] · vol (H ∩ K)` for `K` compact and `H` open: `K` is a disjoint union of
translates of `H ∩ K`. -/
lemma measure_eq_relIndex_mul {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [T2Space A] [MeasurableSpace A] [BorelSpace A] (ν : Measure A)
    [ν.IsAddLeftInvariant] {H K : AddSubgroup A} (hK : IsCompact (K : Set A))
    (hH : IsOpen (H : Set A)) :
    ν K = (H.relIndex K : ℝ≥0∞) * ν ((H : Set A) ∩ K) := by
  classical
  have : Fintype (K ⧸ H.addSubgroupOf K) := fintypeOfIndexNeZero (hK.relIndex_ne_zero_add hH)
  let P (q : K ⧸ H.addSubgroupOf K) : Set A := (fun x ↦ -(q.out : A) + x) ⁻¹' ((H : Set A) ∩ K)
  have h_mem (q : K ⧸ H.addSubgroupOf K) (x : A) :
      x ∈ P q ↔ -(q.out : A) + x ∈ H ∧ x ∈ K :=
    and_congr_right fun _ ↦ K.add_mem_cancel_left (K.neg_mem q.out.2)
  have h_class (q : K ⧸ H.addSubgroupOf K) (x : K) (hx : (x : A) ∈ P q) :
      q = QuotientAddGroup.mk x := by
    conv_lhs => rw [← q.out_eq']
    exact QuotientAddGroup.eq.2 (mem_addSubgroupOf.2 ((h_mem q x).1 hx).1)
  have h_union : (K : Set A) = ⋃ q, P q := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      let q : K ⧸ H.addSubgroupOf K := QuotientAddGroup.mk ⟨x, hx⟩
      have h : (QuotientAddGroup.mk q.out : K ⧸ H.addSubgroupOf K)
          = QuotientAddGroup.mk ⟨x, hx⟩ := q.out_eq'
      exact ⟨q, (h_mem q x).2 ⟨mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h), hx⟩⟩
    · rintro ⟨q, hq⟩
      exact ((h_mem q x).1 hq).2
  have h_disj : Pairwise (Function.onFun Disjoint P) := by
    intro q q' hne
    refine Set.disjoint_left.2 fun x hx hx' ↦ hne ?_
    have hxK : x ∈ K := ((h_mem q x).1 hx).2
    rw [h_class q ⟨x, hxK⟩ hx, h_class q' ⟨x, hxK⟩ hx']
  have h_meas (q : K ⧸ H.addSubgroupOf K) : MeasurableSet (P q) :=
    (hH.measurableSet.inter hK.isClosed.measurableSet).preimage (measurable_const_add _)
  have h_card : H.relIndex K = Fintype.card (K ⧸ H.addSubgroupOf K) := by
    rw [AddSubgroup.relIndex, index_eq_card, Nat.card_eq_fintype_card]
  conv_lhs => rw [h_union]
  rw [measure_iUnion h_disj h_meas, tsum_fintype, h_card]
  simp only [P, measure_preimage_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

section ScalingFactor

variable {A B G : Type _} [Group G] [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [AddGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G A] [ContinuousConstSMul G A] [PolishSpace A]

/-- `1/|g| = [L : gL ∩ L] / [gL : gL ∩ L]`, comparing both volumes with that of `gL ∩ L`. -/
lemma inv_distribHaarChar_eq_relIndex_div (L : AddSubgroup A) (hL_open : IsOpen (L : Set A))
    (hL_compact : IsCompact (L : Set A)) (g : G) :
    (distribHaarChar A g : ℝ)⁻¹ = ((g • L).relIndex L : ℝ) / (L.relIndex (g • L) : ℝ) := by
  borelize A
  have hgL_open : IsOpen ((g • L : AddSubgroup A) : Set A) := by
    rw [coe_pointwise_smul]
    exact hL_open.smul g
  have hgL_compact : IsCompact ((g • L : AddSubgroup A) : Set A) := by
    rw [coe_pointwise_smul]
    exact hL_compact.smul g
  have h1 := measure_eq_relIndex_mul (addHaar : Measure A) hL_compact hgL_open
  have h2 := measure_eq_relIndex_mul (addHaar : Measure A) hgL_compact hL_open
  have h_scale : addHaar ((g • L : AddSubgroup A) : Set A)
      = distribHaarChar A g * addHaar (L : Set A) := by
    rw [coe_pointwise_smul]
    exact (distribHaarChar_mul addHaar g (L : Set A)).symm
  rw [inter_comm] at h2
  have h1' := congrArg ENNReal.toReal h1
  have h2' := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1' h2'
  rw [h_scale, ENNReal.toReal_mul, ENNReal.coe_toReal] at h2'
  set vL := (addHaar (L : Set A)).toReal
  set vN := (addHaar (((g • L : AddSubgroup A) : Set A) ∩ (L : Set A))).toReal
  set χ := (distribHaarChar A g : ℝ)
  have hχ : χ ≠ 0 := NNReal.coe_ne_zero.mpr (distribHaarChar_pos (A := A) (g := g)).ne'
  have hvL : vL ≠ 0 :=
    (toReal_pos (hL_open.measure_ne_zero addHaar ⟨0, L.zero_mem⟩) hL_compact.measure_ne_top).ne'
  have hvN : vN ≠ 0 := right_ne_zero_of_mul (h1' ▸ hvL)
  have hb : (L.relIndex (g • L) : ℝ) ≠ 0 :=
    left_ne_zero_of_mul (h2' ▸ mul_ne_zero hχ hvL)
  have key : χ * ((g • L).relIndex L : ℝ) = (L.relIndex (g • L) : ℝ) := by
    refine mul_right_cancel₀ hvN ?_
    rw [mul_assoc, ← h1', h2']
  rw [← key]
  have ha : ((g • L).relIndex L : ℝ) ≠ 0 := left_ne_zero_of_mul (h1' ▸ hvL)
  field_simp

variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace A] [BorelSpace A]

/-- Scaling factors are preserved by an isomorphism that intertwines the two maps. -/
lemma map_addHaar_eq_smul_of_semiconj (μ : Measure B) [μ.IsAddHaarMeasure] {ν : Measure A}
    [ν.IsAddHaarMeasure] (e : B ≃ₜ+ A) {ψ : A → A} {φ : B → B}
    (h_semiconj : ∀ x : B, e (φ x) = ψ (e x)) (hψ : Measurable ψ) {c : ℝ≥0∞}
    (hν : ν.map ψ = c • ν) : μ.map φ = c • μ := by
  have he : Measurable e := e.continuous.measurable
  have he' : Measurable e.symm := e.symm.continuous.measurable
  set ρ : Measure A := μ.map e with hρ
  have hρν : ρ = ρ.addHaarScalarFactor ν • ν := isAddLeftInvariant_eq_smul _ _
  have hρψ : ρ.map ψ = c • ρ := by
    rw [hρν, Measure.map_smul, hν, smul_comm]
    exact hψ.aemeasurable
  have hφ : φ = e.symm ∘ ψ ∘ e := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← h_semiconj, e.symm_apply_apply]
  have h_back : ρ.map e.symm = μ := by
    rw [hρ, Measure.map_map he' he]
    have : (e.symm ∘ e : B → B) = id := funext e.symm_apply_apply
    rw [this, Measure.map_id]
  calc μ.map φ = (ρ.map ψ).map e.symm := by
        rw [hφ, hρ, Measure.map_map hψ he, Measure.map_map he' (hψ.comp he)]
    _ = c • μ := by
      rw [hρψ, Measure.map_smul, h_back]
      exact he'.aemeasurable

lemma map_const_smul_eq_inv_distribHaarChar_smul {ν : Measure A} [ν.IsAddHaarMeasure] (a : G) :
    ν.map (fun x : A ↦ a • x) = (distribHaarChar A a)⁻¹ • ν := by
  refine Measure.ext fun S hS ↦ ?_
  have h := distribHaarChar_mul ν a ((fun x : A ↦ a • x) ⁻¹' S)
  have h_img : a • ((fun x : A ↦ a • x) ⁻¹' S) = S := by
    rw [preimage_smul, smul_inv_smul]
  rw [h_img] at h
  have hχ : distribHaarChar A a ≠ 0 := (distribHaarChar_pos (A := A) (g := a)).ne'
  rw [map_apply (measurable_const_smul a) hS, Measure.smul_apply, ← h, ENNReal.smul_def,
    smul_eq_mul, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hχ, ENNReal.coe_one, one_mul]

lemma map_smul_eq_inv_distribHaarChar_smul {ν : Measure A} [ν.IsAddHaarMeasure] (a : G) :
    ν.map (fun x : A ↦ a • x) = ENNReal.ofReal (distribHaarChar A a : ℝ)⁻¹ • ν := by
  rw [map_const_smul_eq_inv_distribHaarChar_smul, ← NNReal.coe_inv, ofReal_coe_nnreal]
  rfl

end ScalingFactor

/-- A transformation preserving a compact open subgroup has scaling factor one. -/
private lemma distribHaarChar_eq_one_of_smul_eq {A G : Type*} [Group G] [AddCommGroup A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] [DistribMulAction G A]
    [ContinuousConstSMul G A] [PolishSpace A] (L : AddSubgroup A) (hL_open : IsOpen (L : Set A))
    (hL_compact : IsCompact (L : Set A)) {g : G} (hg : g • L = L) : distribHaarChar A g = 1 := by
  have h := inv_distribHaarChar_eq_relIndex_div L hL_open hL_compact g
  rw [hg, relIndex_self, Nat.cast_one, div_one, inv_eq_one] at h
  exact_mod_cast h

variable {n R : Type _} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [LocallyCompactSpace R]

instance : ContinuousSMul (GL n R) (n → R) where
  continuous_smul := by
    have h : Continuous fun p : GL n R × (n → R) ↦ (p.1 : Matrix n n R).mulVec p.2 :=
      (Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_snd
    exact h

instance : ContinuousConstSMul (GL n R) (n → R) := inferInstance

/-- `1/|a|` for a unit `a`, and `0` for a non-unit. -/
noncomputable def genIndex : MulChar R ℝ :=
  MulChar.ofUnitHom (NNReal.toRealHom.toMonoidHom.comp (distribHaarChar R)).toHomUnits⁻¹

lemma genIndex_eq_inv_distribHaarChar (a : Rˣ) :
    genIndex (a : R) = (distribHaarChar R a : ℝ)⁻¹ := by simp [genIndex]

lemma genIndex_pos (a : Rˣ) : 0 < genIndex (a : R) := by
  rw [genIndex_eq_inv_distribHaarChar]
  exact inv_pos.2 (by exact_mod_cast distribHaarChar_pos (A := R) (g := a))

lemma genIndex_eq_relIndex_div [PolishSpace R] (L : AddSubgroup R) (hL_open : IsOpen (L : Set R))
    (hL_compact : IsCompact (L : Set R)) (u : Rˣ) :
    genIndex (u : R) = ((u • L).relIndex L : ℝ) / (L.relIndex (u • L) : ℝ) := by
  rw [genIndex_eq_inv_distribHaarChar, inv_distribHaarChar_eq_relIndex_div L hL_open hL_compact u]
  norm_cast

/-! ### Counting residues -/

variable [PolishSpace R] {O : Subring R}

/-- For `a ∈ O` invertible in `R`: `1/|a|` is the number of residues `#(O / aO)`. -/
lemma genIndex_eq_card (hO_open : IsOpen (O : Set R)) (hO_compact : IsCompact (O : Set R))
    {a : R} (ha : a ∈ O) (h_unit : IsUnit a) :
    genIndex a = Nat.card (O ⧸ Ideal.span {(⟨a, ha⟩ : O)}) := by
  obtain ⟨u, rfl⟩ := h_unit
  set L : AddSubgroup R := O.toAddSubgroup with hL
  have h_le : u • L ≤ L := by
    rintro x ⟨r, hr, rfl⟩
    exact O.mul_mem ha hr
  have h_one : L.relIndex (u • L) = 1 := relIndex_eq_one.2 h_le
  have h_span : (Ideal.span {(⟨u, ha⟩ : O)}).toAddSubgroup = (u • L).addSubgroupOf L := by
    ext x
    rw [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton', mem_addSubgroupOf]
    show _ ↔ ∃ y ∈ L, u • y = (x : R)
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, r.2, ?_⟩
      rw [Units.smul_def, smul_eq_mul, mul_comm]
      exact congrArg Subtype.val hr
    · rintro ⟨r, hr, h⟩
      refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
      rw [Units.smul_def, smul_eq_mul, mul_comm] at h
      exact h
  rw [genIndex_eq_relIndex_div L hO_open hO_compact u, h_one, Nat.cast_one, div_one,
    AddSubgroup.relIndex, ← h_span, index_eq_card]
  rfl

lemma genIndex_det_eq_one (hO_open : IsOpen (O : Set R)) (hO_compact : IsCompact (O : Set R))
    {V : GL n R} (hV : V ∈ intGL n O) : genIndex V.val.det = 1 := by
  have h_det_mem (M : Matrix n n R) (hM : ∀ i j, M i j ∈ O) : M.det ∈ O := by
    rw [Matrix.det_apply]
    exact sum_mem fun σ _ ↦ O.toAddSubgroup.zsmul_mem (O.prod_mem fun i _ ↦ hM _ _) _
  have h1 : V.val.det ∈ O := h_det_mem _ (mem_intGL.1 hV).1
  have h2 : (V⁻¹).val.det ∈ O := h_det_mem _ (mem_intGL.1 hV).2
  set u : Rˣ := Matrix.GeneralLinearGroup.det V
  have h_inv : ((u⁻¹ : Rˣ) : R) ∈ O := by
    have h : u⁻¹ = Matrix.GeneralLinearGroup.det V⁻¹ := (map_inv _ V).symm
    rw [h]
    exact h2
  have h_stab : u • O.toAddSubgroup = O.toAddSubgroup := by
    ext x
    show (∃ y ∈ O.toAddSubgroup, u • y = x) ↔ x ∈ O.toAddSubgroup
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact O.mul_mem h1 hr
    · intro hx
      exact ⟨((u⁻¹ : Rˣ) : R) * x, O.mul_mem h_inv hx, by
        rw [Units.smul_def, smul_eq_mul, Units.mul_inv_cancel_left]⟩
  have h := distribHaarChar_eq_one_of_smul_eq (A := R) O.toAddSubgroup hO_open hO_compact h_stab
  show genIndex (u : R) = 1
  rw [genIndex_eq_inv_distribHaarChar, h, NNReal.coe_one, inv_one]

lemma distribHaarChar_eq_one_of_mem_intGL (hO_open : IsOpen (O : Set R))
    (hO_compact : IsCompact (O : Set R)) {k : GL n R} (hk : k ∈ intGL n O) :
    distribHaarChar (n → R) k = 1 := by
  set L : AddSubgroup (n → R) := (intVectors O n).toAddSubgroup with hL
  have h_stab : k⁻¹ • L = L := by
    ext v
    have h_mem : v ∈ k⁻¹ • L ↔ k • v ∈ L := by
      show (∃ w ∈ L, k⁻¹ • w = v) ↔ _
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [smul_inv_smul]
      · intro h
        exact ⟨k • v, h, inv_smul_smul k v⟩
    rw [h_mem]
    exact mulVec_mem_intVectors_iff hk
  have h := distribHaarChar_eq_one_of_smul_eq (A := n → R) L (isOpen_intVectors hO_open)
    (isCompact_pi_infinite fun _ ↦ hO_compact) h_stab
  rwa [map_inv, inv_eq_one] at h

/-- A diagonal matrix scales volume by the product of the factors on the coordinates. -/
lemma distribHaarChar_diagGL (d : n → Rˣ) :
    distribHaarChar (n → R) (diagGL d) = ∏ i : n, distribHaarChar R (d i) := by
  borelize R
  obtain ⟨C⟩ : Nonempty (TopologicalSpace.PositiveCompacts R) := inferInstance
  let ν : Measure R := addHaarMeasure C
  let μ : Measure (n → R) := Measure.pi fun _ ↦ ν
  set c : n → NNReal := fun i ↦ (distribHaarChar R (d i))⁻¹ with hc
  have h_coord (i : n) : MeasurePreserving (fun x : R ↦ d i • x) ν (c i • ν) :=
    ⟨measurable_const_smul (d i), map_const_smul_eq_inv_distribHaarChar_smul (d i)⟩
  have h_prod : Measure.pi (fun i ↦ c i • ν) = (∏ i, c i) • μ := by
    refine Measure.pi_eq fun s _ ↦ ?_
    simp only [Measure.smul_apply, μ, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_finsetProd, Finset.prod_mul_distrib]
  have h_map : μ.map (fun x : n → R ↦ diagGL d • x) = (∏ i, c i) • μ := by
    have h := (measurePreserving_pi (fun _ : n ↦ ν) (fun i ↦ c i • ν) h_coord).map_eq
    have h_act : (fun x : n → R ↦ diagGL d • x) = fun x i ↦ d i • x i := by
      funext x i
      exact Matrix.mulVec_diagonal _ x i
    rw [h_act, ← h_prod]
    exact h
  have h_gen := map_const_smul_eq_inv_distribHaarChar_smul (A := n → R) (ν := μ) (diagGL d)
  rw [h_map] at h_gen
  let B : Set (n → R) := Set.univ.pi fun _ ↦ (C : Set R)
  have hB : μ B = 1 := by
    simp only [μ, B, Measure.pi_pi, ν, addHaarMeasure_self, Finset.prod_const_one]
  have h_val := congrArg (fun m : Measure (n → R) ↦ m B) h_gen
  simp only [Measure.smul_apply, hB, ENNReal.smul_def, smul_eq_mul, mul_one,
    ENNReal.coe_inj] at h_val
  rw [hc, Finset.prod_inv_distrib, inv_inj] at h_val
  exact h_val.symm

/-- `|det g|`: by Smith normal form `g = k · diagonal d · k'`, and integral factors have
modulus one. -/
lemma inv_distribHaarChar_GL_eq_genIndex_det (hO_open : IsOpen (O : Set R))
    (hO_compact : IsCompact (O : Set R)) (hO_val : IsValuationPair O) (g : GL n R) :
    (distribHaarChar (n → R) g : ℝ)⁻¹ = genIndex g.val.det := by
  obtain ⟨k, hk, k', hk', d, hg⟩ := hO_val.smith_normal_form g.val
  have h_det : IsUnit g.val.det := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h_det
  have h_prod : IsUnit (∏ i, d i) :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h_det)
  have hd (i : n) : IsUnit (d i) := isUnit_of_dvd_unit (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
    h_prod
  set δ : n → Rˣ := fun i ↦ (hd i).unit with hδ
  have h_factor : g = k * diagGL δ * k' := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, coe_diagGL, hg]
    rfl
  have h_char : distribHaarChar (n → R) g = ∏ i, distribHaarChar R (δ i) := by
    rw [h_factor, map_mul, map_mul, distribHaarChar_eq_one_of_mem_intGL hO_open hO_compact hk,
      distribHaarChar_eq_one_of_mem_intGL hO_open hO_compact hk', one_mul, mul_one,
      distribHaarChar_diagGL]
  have h_gen : genIndex g.val.det = ∏ i, genIndex (δ i : R) := by
    have h_val : g.val.det = k.val.det * (∏ i, (δ i : R)) * k'.val.det := by
      rw [hg, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      rfl
    rw [h_val, map_mul, map_mul, map_prod, genIndex_det_eq_one hO_open hO_compact hk,
      genIndex_det_eq_one hO_open hO_compact hk', one_mul, mul_one]
  rw [h_char, h_gen, NNReal.coe_prod, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (genIndex_eq_inv_distribHaarChar _).symm

end New

end HaarModulus

/-! ## Integral matrices and indices of column lattices -/

section GeneralisedIndex

open Units AddSubgroup MeasureTheory
open scoped Pointwise

namespace New

variable {A : Type*} [CommRing A] {R : Subring A} {n : Type*} [Fintype n] [DecidableEq n]

/-- By the Leibniz formula. -/
lemma IsIntMatrix.det_mem {M : Matrix n n A} (hM : IsIntMatrix R M) : M.det ∈ R := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ ↦ R.toAddSubgroup.zsmul_mem (R.prod_mem fun i _ ↦ hM _ _) _

/-- Each cofactor is the determinant of an integral matrix. -/
lemma IsIntMatrix.adjugate {M : Matrix n n A} (hM : IsIntMatrix R M) :
    IsIntMatrix R M.adjugate := by
  intro i j
  rw [Matrix.adjugate_apply]
  refine IsIntMatrix.det_mem fun a b ↦ ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  · exact hM a b

variable [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A]

/-- `uR ⊆ R`, so `vol (uR) ≤ vol R`. -/
lemma one_le_genIndex [hR : IsAdelic R] {u : A} (hu : u ∈ R) (h_unit : IsUnit u) :
    1 ≤ genIndex u := by
  obtain ⟨h_open, h_compact⟩ := hR.isOpen_isCompact
  obtain ⟨v, rfl⟩ := h_unit
  borelize A
  have h_sub : v • (R : Set A) ⊆ R := by
    rintro x ⟨r, hr, rfl⟩
    exact R.mul_mem hu hr
  have h_le : (distribHaarChar A v : ENNReal) * Measure.addHaar (R : Set A)
      ≤ 1 * Measure.addHaar (R : Set A) := by
    rw [one_mul, distribHaarChar_mul]
    exact measure_mono h_sub
  have h_pos : Measure.addHaar (R : Set A) ≠ 0 :=
    h_open.measure_ne_zero _ ⟨0, R.zero_mem⟩
  have h_one : distribHaarChar A v ≤ 1 := by
    exact_mod_cast (ENNReal.mul_le_mul_iff_left h_pos h_compact.measure_ne_top).1 h_le
  rw [genIndex_eq_inv_distribHaarChar]
  exact (one_le_inv₀ (by exact_mod_cast distribHaarChar_pos (A := A) (g := v))).2
    (by exact_mod_cast h_one)

/-- Conjugation is an additive automorphism fixing `R`, so it preserves the two indices. -/
@[simp]
lemma genIndex_star [hR : IsAdelic R] (a : A) : genIndex (star a) = genIndex a := by
  by_cases ha : IsUnit a
  swap
  · rw [genIndex.map_nonunit ha, genIndex.map_nonunit (mt isUnit_star.1 ha)]
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨h_open, h_compact⟩ := hR.isOpen_isCompact
  set L : AddSubgroup A := R.toAddSubgroup with hL
  let σ : A ≃+ A := starAddEquiv
  have h_image (b : Aˣ) : (star b • L).map σ.toAddMonoidHom = b • L := by
    ext x
    rw [mem_map]
    show _ ↔ ∃ r ∈ L, b • r = x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨r, hr, rfl⟩ := hy
      refine ⟨star r, hR.star_mem hr, ?_⟩
      show (b : A) * star r = star (star (b : A) * r)
      rw [star_mul', star_star]
    · rintro ⟨r, hr, rfl⟩
      refine ⟨star b • star r, smul_mem_pointwise_smul _ _ _ (hR.star_mem hr), ?_⟩
      show star (star (b : A) * star r) = (b : A) * r
      rw [star_mul', star_star, star_star]
  have h_fix : L.map σ.toAddMonoidHom = L := by
    have h := h_image 1
    rwa [star_one, one_smul] at h
  have h_rel (H K : AddSubgroup A) :
      (H.map σ.toAddMonoidHom).relIndex (K.map σ.toAddMonoidHom) = H.relIndex K :=
    relIndex_map_map_of_injective H K σ.injective
  have h_num : (star u • L).relIndex L = (u • L).relIndex L := by
    rw [← h_rel, h_image, h_fix]
  have h_den : L.relIndex (star u • L) = L.relIndex (u • L) := by
    rw [← h_rel, h_image, h_fix]
  have h_star : star (u : A) = ((star u : Aˣ) : A) := (Units.coe_star u).symm
  rw [h_star, genIndex_eq_relIndex_div L h_open h_compact,
    genIndex_eq_relIndex_div L h_open h_compact, h_num, h_den]

omit [StarRing A] [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A]
  [PolishSpace A] in
lemma toAddSubgroup_colLattice (M : GL n A) :
    (colLattice R M.val).toAddSubgroup = M • (intVectors R n).toAddSubgroup := rfl

/-- `[L₀ : L ∩ L₀] / [L : L ∩ L₀] = 1/|det M|` for `L = M L₀`. -/
lemma submoduleIndex_colLattice_div [hR : IsAdelic R] {M : GL n A} :
    (submoduleIndex (colLattice R M.val) (intVectors R n) : ℝ) /
        (submoduleIndex (intVectors R n) (colLattice R M.val) : ℝ) =
      genIndex M.val.det := by
  obtain ⟨h_open, h_compact⟩ := hR.isOpen_isCompact
  have h_index := inv_distribHaarChar_eq_relIndex_div (intVectors R n).toAddSubgroup
    (isOpen_intVectors h_open) (isCompact_pi_infinite fun _ ↦ h_compact) M
  rw [← inv_distribHaarChar_GL_eq_genIndex_det h_open h_compact hR.isValuationPair, h_index]
  rfl

lemma submoduleIndex_colLattice_intVectors [hR : IsAdelic R] {M : GL n A}
    (hM : IsIntMatrix R M.val) :
    submoduleIndex (colLattice R M.val) (intVectors R n) = genIndex M.val.det := by
  have h_le : colLattice R M.val ≤ intVectors R n := colLattice_le fun j i ↦ hM i j
  have h_one : submoduleIndex (intVectors R n) (colLattice R M.val) = 1 :=
    relIndex_eq_one.2 h_le
  have h := submoduleIndex_colLattice_div (R := R) (M := M)
  rwa [h_one, Nat.cast_one, div_one] at h

end New

end GeneralisedIndex
