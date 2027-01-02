import Lib.General.Geometry.GeometricPoints

/-!
# Matching embeddings into `ℂ`, a faithful character, generic points and Galois coverings

Model. Embeddings of a countable ring are matched by choosing transcendentals and then roots.
A generic member of an analytic family is found by the Baire category theorem. A Galois covering is
a finite group acting on the ring of functions, with Galois coordinates `∑ᵢ xᵢ (g yᵢ) = δ_{g,1}`:
the covering equations become finite sums, and fibres are orbits by independence of characters.
-/

noncomputable section

open Cardinal MvPolynomial

namespace New

/-! ## Matching two embeddings of a countable ring -/

/-- Over a countable ring, a transcendence basis of an uncountable algebraically closed field has the
cardinality of the field. -/
lemma card_eq_card_transcendenceBasis {K F : Type} [CommRing K] [Countable K] [Field F]
    [IsAlgClosed F] [Algebra K F] (hF : ℵ₀ < #F) {s : Set F}
    (hs : IsTranscendenceBasis K ((↑) : s → F)) : #F = #s := by
  haveI := (algebraMap K F).domain_nontrivial
  simpa using IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ hs mk_le_aleph0 hF

lemma aleph0_lt_mk_complex : ℵ₀ < #ℂ := by
  rw [mk_complex]; exact aleph0_lt_continuum

/-- Two embeddings of a countable ring, into `ℂ` and into an algebraically closed field of the same
cardinality, differ by an isomorphism of the fields. -/
lemma exists_ringEquiv_extend {L : Type} {K : Type*} [Field L] [IsAlgClosed L] [CommRing K]
    [Countable K] (h_mk : #ℂ = #L) (f : K →+* ℂ) (g : K →+* L)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : ℂ ≃+* L, ∀ a : K, σ (f a) = g a := by
  -- work over the countable subring `f(K)`, which lives in `Type`
  let R : Subring ℂ := f.range
  let e₀ : K ≃+* R := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have : Countable R := e₀.symm.injective.countable
  let gR : R →+* L := g.comp e₀.symm.toRingHom
  algebraize [gR]
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2
    (hg.comp e₀.symm.injective)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  -- the two sets of transcendentals are matched one to one
  have hst : #s = #t := by
    rw [← card_eq_card_transcendenceBasis aleph0_lt_mk_complex hs,
      ← card_eq_card_transcendenceBasis (h_mk ▸ aleph0_lt_mk_complex) ht, h_mk]
  obtain ⟨e⟩ := Cardinal.eq.1 hst
  -- identify the two polynomial subrings, then adjoin all roots on both sides
  let Rs := Algebra.adjoin R (Set.range ((↑) : s → ℂ))
  let Rt := Algebra.adjoin R (Set.range ((↑) : t → L))
  let τ : Rs ≃+* Rt := (hs.1.aevalEquiv.symm.trans
    ((renameEquiv R e).trans ht.1.aevalEquiv)).toRingEquiv
  have : IsAlgClosure Rs ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have : IsAlgClosure Rt L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv ℂ L τ, fun a ↦ ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ L τ (algebraMap R Rs (e₀ a))
  have hτ : τ (algebraMap R Rs (e₀ a)) = algebraMap R Rt (e₀ a) :=
    AlgEquiv.commutes (hs.1.aevalEquiv.symm.trans ((renameEquiv R e).trans ht.1.aevalEquiv)) _
  rw [hτ] at h
  refine h.trans ?_
  change g (e₀.symm (e₀ a)) = g a
  rw [e₀.symm_apply_apply]

/-- An embedding of a countable ring into `ℂ` extends along any embedding into a field of at most
continuum size: send transcendentals to transcendentals, then choose roots. -/
lemma exists_ringHom_complex_extend {D : Type*} {K : Type} [CommRing D] [Countable D] [Field K]
    {f : D →+* K} {φ : D →+* ℂ} (hf : Function.Injective f) (hφ : Function.Injective φ)
    (h_le : #K ≤ #ℂ) : ∃ ψ : K →+* ℂ, ψ.comp f = φ := by
  let R : Subring K := f.range
  let e₀ : D ≃+* R := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have : Countable R := e₀.symm.injective.countable
  let φR : R →+* ℂ := φ.comp e₀.symm.toRingHom
  algebraize [φR]
  have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).2
    (hφ.comp e₀.symm.injective)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R K
  have hts : #t ≤ #s := by
    rw [← card_eq_card_transcendenceBasis aleph0_lt_mk_complex hs]
    exact (mk_set_le t).trans h_le
  obtain ⟨j⟩ := hts
  let T := Algebra.adjoin R (Set.range ((↑) : t → K))
  have hj : AlgebraicIndependent R fun x : t ↦ ((j x : s) : ℂ) := hs.1.comp j j.injective
  let α : T →ₐ[R] ℂ := (aeval fun x : t ↦ ((j x : s) : ℂ)).comp ht.1.aevalEquiv.symm.toAlgHom
  have hα : Function.Injective α :=
    (algebraicIndependent_iff_injective_aeval.1 hj).comp ht.1.aevalEquiv.symm.injective
  algebraize [α.toRingHom]
  have : FaithfulSMul T ℂ := (faithfulSMul_iff_algebraMap_injective T ℂ).2 hα
  have : Algebra.IsAlgebraic T K := ht.isAlgebraic
  let ψ : K →ₐ[T] ℂ := IsAlgClosed.lift
  refine ⟨ψ.toRingHom, RingHom.ext fun a ↦ ?_⟩
  have h1 : ψ (algebraMap T K (algebraMap R T (e₀ a))) = α (algebraMap R T (e₀ a)) :=
    ψ.commutes _
  rw [α.commutes] at h1
  change ψ (f a) = φ a
  refine h1.trans ?_
  change φ (e₀.symm (e₀ a)) = φ a
  rw [e₀.symm_apply_apply]

/-! ## A faithful character of `F̄_pˣ` -/

/-- Extending a primitive root: if `M ∣ N`, every primitive `M`-th root of unity is the `N/M`-th
power of a primitive `N`-th one (units mod `N` surject onto units mod `M`). -/
lemma exists_primitiveRoot_pow_eq {M N : ℕ} [NeZero N] (h : M ∣ N) {ω : ℂ}
    (hω : IsPrimitiveRoot ω M) : ∃ ζ : ℂ, IsPrimitiveRoot ζ N ∧ ζ ^ (N / M) = ω := by
  have hM : NeZero M := ⟨fun h0 ↦ NeZero.ne N (Nat.eq_zero_of_zero_dvd (h0 ▸ h))⟩
  have hζ := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  set ζ₀ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hω₀ : IsPrimitiveRoot (ζ₀ ^ (N / M)) M :=
    hζ.pow (NeZero.pos N) (Nat.div_mul_cancel h).symm
  obtain ⟨a, -, ha, rfl⟩ := (hω₀.isPrimitiveRoot_iff).1 hω
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective h (ZMod.unitOfCoprime a ha)
  set b := (u : ZMod N).val
  have hb : b ≡ a [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have := congrArg (fun x : (ZMod M)ˣ ↦ (x : ZMod M)) hu
    simpa [ZMod.unitsMap_def, b, ZMod.natCast_val] using this
  refine ⟨ζ₀ ^ b, hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u), ?_⟩
  rw [← pow_mul, mul_comm, pow_mul,
    (isOfFinOrder_iff_pow_eq_one.2 ⟨M, NeZero.pos M, hω₀.pow_eq_one⟩).pow_eq_pow_iff_modEq,
    ← hω₀.eq_orderOf]
  exact hb

/-- The units of `F̄_p` embed into `ℂˣ`. -/
theorem exists_injective_unitsHom (k : Type*) [Field k] [Finite k] :
    ∃ χ : (AlgebraicClosure k)ˣ →* ℂˣ, Function.Injective χ := by
  sorry -- enumerate the units; extend along the finite cyclic groups with `exists_primitiveRoot_pow_eq`

/-- The algebraic closure of a finite field has an injective multiplicative character to `ℂ`. -/
theorem exists_injective_mulChar (k : Type*) [Field k] [Finite k] :
    ∃ T : MulChar (AlgebraicClosure k) ℂ, Function.Injective T := by
  obtain ⟨χ, hχ⟩ := exists_injective_unitsHom k
  refine ⟨MulChar.ofUnitHom χ, fun x y h ↦ ?_⟩
  have hu (u : (AlgebraicClosure k)ˣ) : MulChar.ofUnitHom χ (u : AlgebraicClosure k) = χ u :=
    MulChar.ofUnitHom_coe χ u
  have h0 : MulChar.ofUnitHom χ (0 : AlgebraicClosure k) = 0 :=
    MulChar.map_nonunit _ not_isUnit_zero
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · rw [hx, hy]
  · rw [hx, h0, show y = (Units.mk0 y hy : AlgebraicClosure k) from rfl, hu] at h
    exact ((χ _).ne_zero h.symm).elim
  · rw [hy, h0, show x = (Units.mk0 x hx : AlgebraicClosure k) from rfl, hu] at h
    exact ((χ _).ne_zero h).elim
  · rw [show x = (Units.mk0 x hx : AlgebraicClosure k) from rfl,
      show y = (Units.mk0 y hy : AlgebraicClosure k) from rfl, hu, hu] at h
    exact congrArg Units.val (hχ (Units.ext h))

/-- A chosen injective multiplicative character of `F̄_p`. -/
def faithfulChar (k : Type*) [Field k] [Finite k] : MulChar (AlgebraicClosure k) ℂ :=
  Classical.epsilon fun T : MulChar (AlgebraicClosure k) ℂ ↦ Function.Injective T

/-- An algebraically closed field with an injective multiplicative character. -/
class IsFaithfulMulChar (K : Type*) [Field K] (T : outParam (MulChar K ℂ)) :
    Prop extends IsAlgClosed K where
  injective : Function.Injective T

instance faithfulChar_injective {k : Type*} [Field k] [Finite k] :
    IsFaithfulMulChar (AlgebraicClosure k) (faithfulChar k) where
  injective := Classical.epsilon_spec (exists_injective_mulChar k)

end New

namespace New.Variety

/-! ## Generic members of analytic families -/

section Generic

variable {k σ : Type} [CommRing k] [Algebra k ℂ] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℂ P]

lemma analyticOnNhd_aeval_comp {U : Set P} (φ : P → σ → ℂ)
    (hφ : ∀ i, AnalyticOnNhd ℂ (fun z ↦ φ z i) U) (p : MvPolynomial σ k) :
    AnalyticOnNhd ℂ (fun z ↦ aeval (φ z) p) U := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using analyticOnNhd_const
  | add p q hp hq => simpa only [map_add] using! hp.fun_add hq
  | mul_X p j hp => simpa only [map_mul, aeval_X] using! hp.mul (hφ j)

/-- **A generic parameter.** Over a countable ground ring, some point of the family satisfies only
those polynomial equations that hold on the whole connected family: each other equation removes a
closed nowhere dense set, and there are countably many. -/
theorem exists_generic_member [CompleteSpace P] [Countable k] [Finite σ] {U V : Set P}
    (hU : IsOpen U) (hconn : IsPreconnected U) (φ : P → σ → ℂ)
    (hφ : ∀ i, AnalyticOnNhd ℂ (fun z ↦ φ z i) U) (hV : IsOpen V) (hne : (V ∩ U).Nonempty) :
    ∃ b ∈ V ∩ U, ∀ p : MvPolynomial σ k, aeval (φ b) p = 0 → ∀ c ∈ U, aeval (φ c) p = 0 := by
  have : Countable (MvPolynomial σ k) :=
    (MvPolynomial.basisMonomials σ k).repr.injective.countable
  -- the parameters where `p` is allowed
  let D (p : MvPolynomial σ k) : Set P :=
    {z | (∀ c ∈ U, aeval (φ c) p = 0) ∨ z ∈ U ∩ (fun z ↦ aeval (φ z) p) ⁻¹' {0}ᶜ ∨
      z ∈ (closure U)ᶜ}
  have han (p : MvPolynomial σ k) := analyticOnNhd_aeval_comp φ hφ p
  have hopen (p : MvPolynomial σ k) : IsOpen (D p) := by
    by_cases h : ∀ c ∈ U, aeval (φ c) p = 0
    · convert isOpen_univ
      exact Set.eq_univ_of_forall fun _ ↦ Or.inl h
    have : D p = (U ∩ (fun z ↦ aeval (φ z) p) ⁻¹' {0}ᶜ) ∪ (closure U)ᶜ :=
      Set.ext fun z ↦ ⟨fun hz ↦ hz.resolve_left h, Or.inr⟩
    rw [this]
    exact ((han p).continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton).union
      isClosed_closure.isOpen_compl
  have hdense (p : MvPolynomial σ k) : Dense (D p) := by
    refine dense_iff_inter_open.2 fun W hW hWne ↦ ?_
    by_cases h : ∀ c ∈ U, aeval (φ c) p = 0
    · obtain ⟨z, hz⟩ := hWne
      exact ⟨z, hz, Or.inl h⟩
    by_cases hWU : (W ∩ U).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hWU
      by_contra hc
      have h0 : (fun z ↦ aeval (φ z) p) =ᶠ[nhds z₀] 0 := by
        filter_upwards [(hW.inter hU).mem_nhds hz₀] with z hz
        by_contra hne0
        exact hc ⟨z, hz.1, Or.inr (Or.inl ⟨hz.2, hne0⟩)⟩
      exact h fun c hcU ↦ (han p).eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz₀.2 h0 hcU
    · obtain ⟨z, hz⟩ := hWne
      refine ⟨z, hz, Or.inr (Or.inr fun hcl ↦ hWU ?_)⟩
      exact mem_closure_iff.1 hcl W hW hz
  have := dense_iInter_of_isOpen hopen hdense
  obtain ⟨b, hb, hbVU⟩ := this.exists_mem_open (hV.inter hU) hne
  refine ⟨b, hbVU, fun p hp c hc ↦ ?_⟩
  rcases Set.mem_iInter.1 hb p with h | h | h
  · exact h c hc
  · exact absurd hp h.2
  · exact absurd (subset_closure hbVU.2) h

end Generic

/-! ## Reduced closures -/

/-- The smallest zero set containing a family of points. -/
def reducedClosure {K σ : Type} [Field K] (D : Set (σ → K)) : Set (σ → K) :=
  {v | ∀ p : MvPolynomial σ K, (∀ w ∈ D, eval w p = 0) → eval v p = 0}

/-- The family is dense in its closure. -/
lemma isZeroDense_reducedClosure {K σ : Type} [Field K] (D : Set (σ → K)) :
    IsZeroDense D (reducedClosure D) :=
  ⟨fun _ hv _ hp ↦ hp _ hv, fun p hp _ hv ↦ hv p hp⟩

/-! ## Galois coverings -/

section Galois

variable {G B : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing B] [MulSemiringAction G B]

/-- Galois coordinates for the action of `G` on the functions `B`. -/
def IsGaloisCoordinates {I : Type*} [Fintype I] (x y : I → B) : Prop :=
  ∀ g : G, ∑ i, x i * g • y i = if g = 1 then 1 else 0

/-- The trace: the sum over the orbit. -/
def orbitSum (b : B) : B := ∑ g : G, g • b

lemma smul_orbitSum (h : G) (b : B) : h • orbitSum (G := G) b = orbitSum (G := G) b := by
  simp only [orbitSum, Finset.smul_sum, smul_smul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ rfl

/-- A free action (no nontrivial `g` acts trivially modulo any maximal ideal) has Galois
coordinates: the delta function at `1` is a product of the freeness relations. -/
theorem exists_galoisCoordinates
    (free : ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun b : B ↦ b - g • b) = ⊤) :
    ∃ (n : ℕ) (x y : Fin n → B), IsGaloisCoordinates (G := G) x y := by
  classical
  -- functions `g ↦ g • y`; their `B`-span is closed under products
  let ev : B →* (G → B) :=
    { toFun := fun y g ↦ g • y
      map_one' := funext fun g ↦ smul_one g
      map_mul' := fun a b ↦ funext fun g ↦ smul_mul' g a b }
  let M := Algebra.adjoin B (Set.range ev)
  have hM : Subalgebra.toSubmodule M = Submodule.span B (Set.range ev) := by
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
  have hfac (g : G) (hg : g ≠ 1) : ∃ F ∈ M, F 1 = 1 ∧ F g = 0 := by
    have h1 : (1 : B) ∈ Ideal.span (Set.range fun b : B ↦ b - g • b) := by
      rw [free g hg]; trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
    refine ⟨∑ b ∈ c.support, c b • (ev b - algebraMap B (G → B) (g • b)), ?_, ?_, ?_⟩
    · exact sum_mem fun b _ ↦ M.smul_mem
        (sub_mem (Algebra.subset_adjoin ⟨b, rfl⟩) (M.algebraMap_mem _)) _
    · rw [Finset.sum_apply, ← hc]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [ev]
    · rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun b _ ↦ by simp [ev]
  choose F hF hF1 hFg using hfac
  let δ : G → B := ∏ g : {g : G // g ≠ 1}, F g.1 g.2
  have hδ : δ ∈ Submodule.span B (Set.range ev) := by
    rw [← hM]
    exact M.prod_mem fun g _ ↦ hF _ _
  have hval (h : G) : δ h = if h = 1 then 1 else 0 := by
    simp only [δ, Finset.prod_apply]
    split_ifs with hh
    · subst hh
      exact Finset.prod_eq_one fun g _ ↦ hF1 _ _
    · exact Finset.prod_eq_zero (Finset.mem_univ ⟨h, hh⟩) (hFg _ _)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hδ
  refine ⟨c.support.card, fun i ↦ c (c.support.equivFin.symm i).1,
    fun i ↦ (c.support.equivFin.symm i).1, fun h ↦ ?_⟩
  rw [← hval h, ← hc,
    Equiv.sum_comp c.support.equivFin.symm (fun b : c.support ↦ c b.1 * h • b.1),
    Finset.sum_coe_sort c.support (fun b ↦ c b * h • b), Finsupp.sum, Finset.sum_apply]
  rfl

namespace IsGaloisCoordinates

variable {I : Type*} [Fintype I] {x y : I → B} (h : IsGaloisCoordinates (G := G) x y)
include h

/-- **Reconstruction formula**: `b = ∑ xᵢ tr(yᵢ b)`, so the `xᵢ` generate `B` over the invariants. -/
lemma eq_sum_orbitSum (b : B) : b = ∑ i, x i * orbitSum (G := G) (y i * b) := by
  have : ∑ i, x i * orbitSum (G := G) (y i * b) = ∑ g : G, (∑ i, x i * g • y i) * g • b := by
    simp only [orbitSum, Finset.mul_sum, Finset.sum_mul, smul_mul', mul_assoc]
    exact Finset.sum_comm
  rw [this]
  simp [h _]

/-- Every function on `G` is `g ↦ ∑ uⱼ (g vⱼ)`: the covering splits after pull-back to itself. -/
lemma splitting_surjective (F : G → B) :
    ∃ (n : ℕ) (u v : Fin n → B), ∀ g : G, ∑ j, u j * g • v j = F g := by
  let e := Fintype.equivFin (G × I)
  refine ⟨Fintype.card (G × I), fun j ↦ F (e.symm j).1 * x (e.symm j).2,
    fun j ↦ (e.symm j).1⁻¹ • y (e.symm j).2, fun g ↦ ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : G × I ↦ F p.1 * x p.2 * g • p.1⁻¹ • y p.2),
    Fintype.sum_prod_type]
  have (a : G) : ∑ i, F a * x i * g • a⁻¹ • y i = F a * if a = g then 1 else 0 := by
    have e1 : (g * a⁻¹ = 1) = (a = g) := propext (by rw [mul_inv_eq_one, eq_comm])
    simp only [smul_smul, mul_assoc, ← Finset.mul_sum, h (g * a⁻¹), e1]
  simp [this]

/-- **Fibres are orbits**: two field points that agree on the invariant functions differ by the
action. The reconstruction formula writes `ψ` as a combination of the characters `φ ∘ g`. -/
theorem exists_apply_eq_of_apply_eq {L : Type*} [Field L] (φ ψ : B →+* L)
    (hinv : ∀ b : B, φ (orbitSum (G := G) b) = ψ (orbitSum (G := G) b)) :
    ∃ g : G, ∀ b : B, ψ b = φ (g • b) := by
  by_contra hc
  let χ (g : G) : B →* L := (φ.comp (MulSemiringAction.toRingHom G B g)).toMonoidHom
  have hnot : (ψ : B →* L) ∉ Set.range χ := by
    rintro ⟨g, hg⟩
    exact hc ⟨g, fun b ↦ (DFunLike.congr_fun hg b).symm⟩
  refine (linearIndependent_monoidHom B L).notMem_span_image hnot ?_
  have hexp : (ψ : B → L) = ∑ g : G, (∑ i, ψ (x i) * φ (g • y i)) • (χ g : B → L) := by
    funext b
    conv_lhs => rw [h.eq_sum_orbitSum b]
    simp only [map_sum, map_mul, ← hinv]
    simp only [map_sum, map_mul, orbitSum, smul_mul', Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    rfl
  change (ψ : B → L) ∈ Submodule.span L _
  rw [hexp]
  exact Submodule.sum_mem _ fun g _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨χ g, ⟨g, rfl⟩, rfl⟩)

/-- The action on a field point is free, so a fibre has exactly `|G|` points. -/
theorem eq_of_apply_smul_eq {L : Type*} [CommRing L] [Nontrivial L] (φ : B →+* L) {g g' : G}
    (heq : ∀ b : B, φ (g • b) = φ (g' • b)) : g = g' := by
  by_contra hne
  have hu : g⁻¹ * g' ≠ 1 := fun hc ↦ hne (inv_mul_eq_one.1 hc)
  have h0 := congrArg (fun b ↦ φ (g • b)) (h (g⁻¹ * g'))
  have h1 := congrArg (fun b ↦ φ (g • b)) (h 1)
  simp only [if_neg hu, smul_zero, map_zero, Finset.smul_sum, map_sum, smul_mul', map_mul,
    smul_smul, mul_inv_cancel_left] at h0
  simp only [if_true, Finset.smul_sum, map_sum, smul_mul', map_mul, one_smul, smul_one,
    map_one] at h1
  simp only [← heq] at h0
  exact one_ne_zero (h1.symm.trans h0)

/-- A function fixed by `G` is a trace: descent of invariants. -/
lemma eq_orbitSum_of_invariant {b c : B} (hc : orbitSum (G := G) c = 1)
    (hb : ∀ g : G, g • b = b) : b = orbitSum (G := G) (c * b) := by
  simp only [orbitSum, smul_mul', hb, ← Finset.sum_mul]
  rw [← orbitSum, hc, one_mul]

end IsGaloisCoordinates

end Galois

end New.Variety

end
