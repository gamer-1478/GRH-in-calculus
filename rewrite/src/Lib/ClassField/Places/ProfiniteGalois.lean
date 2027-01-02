import Lib.ClassField.GaloisCohomology.ContinuousCocycles

/-!
# Galois groups as permutations of roots

Model. An element of `Γ` is a permutation of algebraic numbers; two elements are close when they
agree on a finite set of numbers. A number `α` has a finite orbit and is a root of
`∏ (X - β)` over that orbit, whose coefficients lie in the base field. Hence any embedding that
agrees with `j` on the base sends `α` to some `j (g α)`; a primitive element handles finitely many
numbers at once and compactness handles all of them. Restriction maps and the Galois
correspondence follow.
-/

open Function MulSemiringAction InfiniteGalois Subgroup Units IntermediateField IsScalarTower Module
  Fact Subtype DFunLike MulAction Topology algebraMap Polynomial

namespace New

/-- The algebraic numbers are an algebraic closure of every field of characteristic zero inside
them. -/
instance {K : Type*} [Field K] [CharZero K] [Algebra K Ω] : IsAlgClosure K Ω where
  isAlgClosed := inferInstance
  isAlgebraic := .tower_top (K := ℚ) K

/-- A chosen embedding of the number field `K` into the algebraic numbers. -/
noncomputable def Ω.fieldEmb (K : Type*) [Field K] [NumberField K] : K →+* Ω := Classical.ofNonempty

section

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  (H U : Subgroup Γ) [h : IsClosed (X := Γ) H] [Fact (IsOpen (X := Γ) U)]

instance (U : OpenSubgroup Γ) : Fact (IsOpen (X := Γ) U.toSubgroup) := ⟨U.isOpen⟩

instance [IsGalois K Ω] : IsProGalois Gal(Ω/K) K Ω := ⟨stabilizer_isOpen_of_isIntegral⟩

/-- An open subgroup is closed. -/
instance [ContinuousMul Γ] : IsClosed (X := Γ) U := U.isClosed_of_isOpen out

/-- A closed subgroup of a compact group is compact. -/
instance [CompactSpace Γ] : CompactSpace H := isCompact_iff_compactSpace.mp h.isCompact

end

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]
  (H U : Subgroup Γ) [h : IsClosed (X := Γ) H] [Fact (IsOpen (X := Γ) U)]
  {Γ' L Ω' : Type*} [Group Γ'] [TopologicalSpace Γ'] [Field L] [Field Ω'] [Algebra L Ω']
  [MulSemiringAction Γ' Ω'] (j : Ω →+* Ω')

/-- A closed subgroup is the Galois group over its fixed field. -/
instance : @IsProGalois H (fixedFieldOf H) Ω _ _ _ inferInstance _ _ :=
  ⟨fun x ↦ (G.isOpen_stabilizer x).preimage continuous_subtype_val⟩

include G

/-! ### The topology of `Γ` and its action on `Ω` -/

/-- `g ↦ g x` is locally constant: it does not change on the coset `g · Stab x`. -/
lemma isLocallyConstant_smul (x : Ω) : IsLocallyConstant fun g : Γ ↦ g • x := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun g ↦
    ⟨(fun g' ↦ g⁻¹ * g') ⁻¹' (stabilizer Γ x : Set Γ),
      (G.isOpen_stabilizer x).preimage (continuous_const_mul g⁻¹), ?_, fun g' hg' ↦ ?_⟩
  · show (g⁻¹ * g) • x = x
    rw [inv_mul_cancel, one_smul]
  · have h_fix : (g⁻¹ * g') • x = x := hg'
    rwa [mul_smul, inv_smul_eq_iff] at h_fix

/-- A condition on `g x` defines a closed set of `g`. -/
lemma isClosed_setOf_smul (x : Ω) (P : Ω → Prop) : IsClosed {g : Γ | P (g • x)} := by
  let _ : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  exact (isClosed_discrete {y : Ω | P y}).preimage (isLocallyConstant_smul (Γ := Γ) x).continuous

/-- Closeness means agreement on finitely many numbers: every neighbourhood of `σ` contains all
`τ` that agree with `σ` on a suitable finite set. -/
lemma exists_finset_smul_eq_subset {U : Set Γ} (hU : IsOpen U) {σ : Γ} (hσ : σ ∈ U) :
    ∃ S : Finset Ω, ∀ τ : Γ, (∀ x ∈ S, τ • x = σ • x) → τ ∈ U := by
  have h_empty : Uᶜ ∩ ⋂ x : Ω, {τ : Γ | τ • x = σ • x} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun τ ⟨hτ, h_all⟩ ↦ hτ ?_
    have h_eq : τ = σ := G.faithful.eq_of_smul_eq_smul fun x ↦ Set.mem_iInter.mp h_all x
    rwa [h_eq]
  obtain ⟨S, hS⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun x : Ω ↦ {τ : Γ | τ • x = σ • x})
    (fun x ↦ isClosed_setOf_smul x fun y ↦ y = σ • x) h_empty
  refine ⟨S, fun τ hτ ↦ by_contra fun h_out ↦ ?_⟩
  have h_mem : τ ∈ Uᶜ ∩ ⋂ x ∈ S, {τ : Γ | τ • x = σ • x} :=
    ⟨h_out, Set.mem_iInter₂.mpr hτ⟩
  rwa [hS] at h_mem

/-- A map `φ` with `j (φ g x) = g (j x)` is continuous: finitely many values of `φ g` are read off
from finitely many values of `g`. -/
lemma continuous_of_equivariant_emb [IsProGalois Γ' L Ω'] {φ : Γ' → Γ}
    (hφ : ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x) : Continuous φ := by
  refine continuous_def.mpr fun U hU ↦ isOpen_iff_forall_mem_open.mpr fun g hg ↦ ?_
  obtain ⟨S, hS⟩ := exists_finset_smul_eq_subset hU hg
  refine ⟨⋂ x ∈ S, {g' : Γ' | g' • j x = g • j x}, fun g' hg' ↦ hS (φ g') fun x hx ↦ ?_,
    isOpen_biInter_finset fun x _ ↦ (isLocallyConstant_smul (j x)).isOpen_fiber _,
    Set.mem_iInter₂.mpr fun _ _ ↦ rfl⟩
  have h_at : g' • j x = g • j x := Set.mem_iInter₂.mp hg' x hx
  exact j.injective (by rw [hφ, hφ, h_at])

/-! ### Extending from the base field -/

/-- One number: `α` is a root of `∏ (X - β)` over its orbit, which has coefficients in `K`. -/
private lemma exists_apply_smul_eq_one (j' : Ω →+* Ω')
    (h_agree : j.comp (algebraMap K Ω) = j'.comp (algebraMap K Ω)) (α : Ω) :
    ∃ g : Γ, j (g • α) = j' α := by
  have : Finite (Γ ⧸ stabilizer Γ α) :=
    Subgroup.quotient_finite_of_isOpen _ (G.isOpen_stabilizer α)
  have h_fin : (orbit Γ α).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ (orbitEquivQuotientStabilizer Γ α).symm)
  set P : Ω[X] := ∏ β ∈ h_fin.toFinset, (X - C β) with hP
  have h_mem (β : Ω) : β ∈ h_fin.toFinset ↔ β ∈ orbit Γ α := h_fin.mem_toFinset
  have h_stable (g : Γ) (β : Ω) (hβ : β ∈ orbit Γ α) : g • β ∈ orbit Γ α := by
    obtain ⟨g₀, rfl⟩ := hβ
    exact ⟨g * g₀, mul_smul g g₀ α⟩
  have h_inv (g : Γ) : P.map (toRingHom Γ Ω g) = P := by
    rw [hP, Polynomial.map_prod]
    refine Finset.prod_nbij' (g • ·) (g⁻¹ • ·) (fun β hβ ↦ ?_) (fun β hβ ↦ ?_)
      (fun β _ ↦ inv_smul_smul g β) (fun β _ ↦ smul_inv_smul g β) (fun β _ ↦ ?_)
    · exact (h_mem _).mpr (h_stable g β ((h_mem β).mp hβ))
    · exact (h_mem _).mpr (h_stable g⁻¹ β ((h_mem β).mp hβ))
    · rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
  have h_coeff (n : ℕ) : ∃ y : K, algebraMap K Ω y = P.coeff n := by
    refine G.isInvariant.isInvariant _ fun g ↦ ?_
    have h_n := congrArg (fun Q : Ω[X] ↦ Q.coeff n) (h_inv g)
    rwa [coeff_map] at h_n
  have h_map : P.map j = P.map j' := by
    refine Polynomial.ext fun n ↦ ?_
    obtain ⟨y, hy⟩ := h_coeff n
    rw [coeff_map, coeff_map, ← hy]
    exact RingHom.congr_fun h_agree y
  have h_root : P.eval α = 0 := by
    rw [hP, eval_prod]
    exact Finset.prod_eq_zero ((h_mem α).mpr (mem_orbit_self α)) (by rw [eval_sub, eval_X, eval_C,
      sub_self])
  have h_root' : (P.map j).eval (j' α) = 0 := by
    rw [h_map, eval_map_apply, h_root, map_zero]
  rw [hP, Polynomial.map_prod, eval_prod] at h_root'
  obtain ⟨β, hβ, h0⟩ := Finset.prod_eq_zero_iff.mp h_root'
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at h0
  obtain ⟨g, hg⟩ := (h_mem β).mp hβ
  refine ⟨g, ?_⟩
  rw [h0, ← hg]

/-- Finitely many numbers: they are rational functions of one primitive element. -/
private lemma exists_apply_smul_eq_finset (j' : Ω →+* Ω')
    (h_agree : j.comp (algebraMap K Ω) = j'.comp (algebraMap K Ω)) (S : Finset Ω) :
    ∃ g : Γ, ∀ x ∈ S, j (g • x) = j' x := by
  have : IsGalois K Ω := G.toIsGalois
  have : FiniteDimensional K (adjoin K (S : Set Ω)) :=
    finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K (adjoin K (S : Set Ω))
  have h_gen : K⟮(α : Ω)⟯ = adjoin K (S : Set Ω) := by
    have h_map := congrArg (IntermediateField.map (adjoin K (S : Set Ω)).val) hα
    rwa [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val] at h_map
  obtain ⟨g, hg⟩ := exists_apply_smul_eq_one (Γ := Γ) j j' h_agree (α : Ω)
  refine ⟨g, fun x hx ↦ ?_⟩
  have hxα : x ∈ K⟮(α : Ω)⟯ := by
    rw [h_gen]
    exact subset_adjoin K _ hx
  obtain ⟨r, s, h_frac⟩ := (mem_adjoin_simple_iff K x).mp hxα
  have h_base : (j.comp (toRingHom Γ Ω g)).comp (algebraMap K Ω) = j'.comp (algebraMap K Ω) := by
    rw [← h_agree]
    exact RingHom.ext fun y ↦ congrArg j (smul_algebraMap g y)
  have h_poly (p : K[X]) :
      (j.comp (toRingHom Γ Ω g)) (aeval (α : Ω) p) = j' (aeval (α : Ω) p) := by
    have h_gen_val : (j.comp (toRingHom Γ Ω g)) (α : Ω) = j' (α : Ω) := hg
    rw [aeval_def, hom_eval₂, hom_eval₂, h_base, h_gen_val]
  change (j.comp (toRingHom Γ Ω g)) x = j' x
  rw [h_frac, map_div₀, map_div₀, h_poly, h_poly]

variable (Γ) in
/-- Two ring maps `Ω → Ω'` that agree on `K` differ by an element of `Γ`. -/
lemma exists_apply_smul_eq_of_comp_algebraMap_eq (j' : Ω →+* Ω')
    (h_agree : j.comp (algebraMap K Ω) = j'.comp (algebraMap K Ω)) :
    ∃ g : Γ, ∀ x : Ω, j (g • x) = j' x := by
  have h_ne : (Set.univ ∩ ⋂ x : Ω, {g : Γ | j (g • x) = j' x}).Nonempty := by
    refine isCompact_univ.inter_iInter_nonempty _
      (fun x ↦ isClosed_setOf_smul x fun y ↦ j y = j' x) fun S ↦ ?_
    obtain ⟨g, hg⟩ := exists_apply_smul_eq_finset (Γ := Γ) j j' h_agree S
    exact ⟨g, Set.mem_univ g, Set.mem_iInter₂.mpr hg⟩
  obtain ⟨g, -, hg⟩ := h_ne
  exact ⟨g, Set.mem_iInter.mp hg⟩

variable (Γ Γ')

/-- Every `K`-automorphism of `Ω` is given by an element of `Γ`. -/
lemma toAlgAut_surjective : Surjective (toAlgAut Γ K Ω) := by
  intro σ
  obtain ⟨g, hg⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Γ (RingHom.id Ω)
    σ.toRingEquiv.toRingHom (RingHom.ext fun y ↦ (σ.commutes y).symm)
  exact ⟨g, AlgEquiv.ext hg⟩

/-- The units of `K` are exactly the `Γ`-invariant units of `Ω`. -/
lemma DiscreteUnits.ofBase_bijective : Bijective (ofBase Γ Ω (K := K)) := by
  refine ⟨fun a b h_eq ↦ ?_, fun x ↦ ?_⟩
  · have h_val := congrArg (fun z ↦ ((z.1.toMul : Ωˣ) : Ω)) h_eq
    exact congrArg Additive.ofMul (Units.ext ((algebraMap K Ω).injective h_val))
  · obtain ⟨y, hy⟩ : ∃ y : K, algebraMap K Ω y = ((x.1.toMul : Ωˣ) : Ω) :=
      G.isInvariant.isInvariant _ fun g ↦
        congrArg (fun v : DiscreteUnits Ω ↦ ((v.toMul : Ωˣ) : Ω)) (x.2 g)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact (x.1.toMul : Ωˣ).ne_zero hy.symm
    exact ⟨Additive.ofMul (Units.mk0 y hy0), Subtype.ext
      (congrArg Additive.ofMul (Units.ext hy))⟩

/-! ### Restriction maps -/

/-- Restriction along `j : Ω → Ω'` when `Γ'` fixes `j K`. -/
lemma exists_galois_restrict [IsProGalois Γ' L Ω']
    (h_fix : ∀ (g : Γ') (x : K), g • j (algebraMap K Ω x) = j (algebraMap K Ω x)) :
    ∃ φ : Γ' →ₜ* Γ, ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x := by
  choose f hf using fun g : Γ' ↦ exists_apply_smul_eq_of_comp_algebraMap_eq Γ (K := K) j
    ((toRingHom Γ' Ω' g).comp j) (RingHom.ext fun x ↦ (h_fix g x).symm)
  have hf' (g : Γ') (x : Ω) : j (f g • x) = g • j x := hf g x
  have h_one : f 1 = 1 := G.faithful.eq_of_smul_eq_smul fun x ↦ j.injective (by
    rw [hf', one_smul, one_smul])
  have h_mul (a b : Γ') : f (a * b) = f a * f b := G.faithful.eq_of_smul_eq_smul fun x ↦
    j.injective (by rw [hf', mul_smul, mul_smul, hf', hf'])
  exact ⟨⟨⟨⟨f, h_one⟩, h_mul⟩, continuous_of_equivariant_emb j hf'⟩, hf'⟩

variable {Γ Γ'} [Algebra K L] [Algebra L Ω] [MulSemiringAction Γ' Ω] [IsScalarTower K L Ω]
  [J : IsProGalois Γ' L Ω] (φ : Γ' →* Γ)

include J in
omit [Algebra K L] [IsScalarTower K L Ω] in
/-- A homomorphism respecting the actions on `Ω` is a closed embedding. -/
lemma isClosedEmbedding_of_smul_eq_smul (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    IsClosedEmbedding φ := by
  have h_cont : Continuous φ := continuous_of_equivariant_emb (RingHom.id Ω) hφ
  refine h_cont.isClosedEmbedding fun a b h_eq ↦ J.faithful.eq_of_smul_eq_smul fun x : Ω ↦ ?_
  rw [← hφ a, ← hφ b, h_eq]

omit [Algebra K L] [IsScalarTower K L Ω] in
/-- Its range is the subgroup fixing `L`. -/
lemma range_eq_fixingSubgroup_of_smul_eq_smul (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    φ.range = fixingSubgroup Γ (Set.range (algebraMap L Ω)) := by
  ext g
  rw [_root_.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨g', rfl⟩ _ ⟨y, rfl⟩
    rw [hφ]
    exact smul_algebraMap g' y
  · intro hg
    obtain ⟨g', hg'⟩ := exists_apply_smul_eq_of_comp_algebraMap_eq Γ' (K := L) (RingHom.id Ω)
      (toRingHom Γ Ω g) (RingHom.ext fun y ↦ (hg _ ⟨y, rfl⟩).symm)
    refine ⟨g', G.faithful.eq_of_smul_eq_smul fun x : Ω ↦ ?_⟩
    rw [hφ]
    exact hg' x

/-- Its range has index `[L : K]` (both `0` if the degree is infinite). -/
lemma index_range_eq_finrank_of_smul_eq_smul (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x) :
    φ.range.index = finrank K L := by
  have : IsGalois K Ω := G.toIsGalois
  have h_deg : finrank K L = (toAlgHom K L Ω).fieldRange.fixingSubgroup.index := by
    rw [← finrank_eq_fixingSubgroup_index]
    exact (toAlgHom K L Ω).equivFieldRange.toLinearEquiv.finrank_eq
  have h_pull : φ.range =
      (toAlgHom K L Ω).fieldRange.fixingSubgroup.comap (toAlgAut Γ K Ω) := by
    rw [range_eq_fixingSubgroup_of_smul_eq_smul φ hφ]
    ext g
    rw [_root_.mem_fixingSubgroup_iff, Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff]
    rfl
  rw [h_deg, h_pull]
  exact index_comap_of_surjective _ (toAlgAut_surjective Γ)

/-- Restriction to a larger base field `L`: a closed embedding onto the subgroup fixing `L`, of
index `[L : K]`. -/
lemma isClosedEmbedding_galois_restrict (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x := by tauto) :
    IsClosedEmbedding φ ∧
    φ.range = fixingSubgroup Γ (Set.range (algebraMap L Ω)) ∧
    φ.range.index = finrank K L :=
  ⟨isClosedEmbedding_of_smul_eq_smul φ hφ, range_eq_fixingSubgroup_of_smul_eq_smul φ hφ,
    index_range_eq_finrank_of_smul_eq_smul φ hφ⟩

/-- For `[L : K]` finite it is an open embedding. -/
lemma isOpenEmbedding_galois_restrict (hφ : ∀ (g : Γ') (x : Ω), φ g • x = g • x)
    [Module.Finite K L] : IsOpenEmbedding φ := by
  have h_closed := isClosedEmbedding_of_smul_eq_smul φ hφ
  have : φ.range.FiniteIndex := ⟨by
    rw [index_range_eq_finrank_of_smul_eq_smul (K := K) (L := L) φ hφ]
    exact finrank_pos.ne'⟩
  exact ⟨h_closed.isEmbedding, isOpen_of_isClosed_of_finiteIndex φ.range h_closed.isClosed_range⟩

/-! ### The Galois correspondence -/

/-- The numbers fixed by everything that fixes `L` are those of `L`. -/
lemma fixedFieldOf_fixingSubgroup (L : IntermediateField K Ω) :
    fixedFieldOf (fixingSubgroup Γ (L : Set Ω)) = L := by
  have : IsGalois K Ω := G.toIsGalois
  ext x
  constructor
  · intro hx
    rw [← fixedField_fixingSubgroup L]
    refine fun ⟨σ, hσ⟩ ↦ ?_
    obtain ⟨g, rfl⟩ := toAlgAut_surjective Γ σ
    exact hx ⟨g, (_root_.mem_fixingSubgroup_iff Γ).mpr fun y hy ↦
      (IntermediateField.mem_fixingSubgroup_iff L _).mp hσ y hy⟩
  · exact fun hx g ↦ (_root_.mem_fixingSubgroup_iff Γ).mp g.2 x hx

/-- A subgroup acting as the Galois group of `Ω / L` is the subgroup fixing `L`, of index
`[L : K]`. -/
lemma eq_fixingSubgroup_of_isProGalois {V : Subgroup Γ} [J : IsProGalois V L Ω] :
    V = fixingSubgroup Γ (Set.range (algebraMap L Ω)) ∧ V.index = finrank K L := by
  have h := isClosedEmbedding_galois_restrict (K := K) (L := L) V.subtype fun _ _ ↦ rfl
  rw [V.range_subtype] at h
  exact h.2

/-- The subgroup fixing the fixed field of a closed `H` is `H`. -/
lemma fixingSubgroup_fixedFieldOf : fixingSubgroup Γ (fixedFieldOf H : Set Ω) = H := by
  have h := (eq_fixingSubgroup_of_isProGalois (K := K) (L := fixedFieldOf H) (V := H)).1
  have h_range : Set.range (algebraMap (fixedFieldOf H) Ω) = (fixedFieldOf H : Set Ω) :=
    Subtype.range_coe
  rw [h_range] at h
  exact h.symm

/-- The fixed field of a closed `H` has degree the index of `H`. -/
lemma finrank_fixedFieldOf : finrank K (fixedFieldOf H) = H.index :=
  (eq_fixingSubgroup_of_isProGalois (K := K) (L := fixedFieldOf H) (V := H)).2.symm

/-- The fixed field of an open subgroup is finite over `K`. -/
instance finiteDimensional_fixedFieldOf : FiniteDimensional K (fixedFieldOf U) := by
  have : Finite (Γ ⧸ U) := U.quotient_finite_of_isOpen out
  refine .of_finrank_pos ?_
  rw [finrank_fixedFieldOf U]
  exact Nat.card_pos

instance [NumberField K] : NumberField (fixedFieldOf U) := .of_module_finite K _

end New
