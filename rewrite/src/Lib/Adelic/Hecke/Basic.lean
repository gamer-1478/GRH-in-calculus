import Lib.Base

/-!
# Hecke operators as sums over cosets

Model: the integral of a right `K`-invariant function over `G` for the measure with `vol K = 1` is
its sum over the cosets `g K` (`New.cosetIntegral`). This sum can be taken over any representatives
and is unchanged by the substitution `g ↦ x g`. The Hecke operator of `f`, applied to a `K`-fixed
vector `v`, is the integral of `g ↦ f g • π g v`: a finite matrix of neighbouring cosets acting on
vectors. A level space is a common eigenspace, and a class sum is a sum over double cosets weighted
by the inverse orders of the stabilisers.
-/

noncomputable section

namespace New

section HeckeDefs

open DoubleCoset MeasureTheory Subgroup

variable (A G W : Type*) [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W]

/-- A representation in `Rep A G` may be applied to a group element as a function. -/
scoped instance : CoeFun (Rep A G) (G → Module.End A ·) := ⟨(·.ρ)⟩

/-- The right regular representation of G on functions G → W: (g·F)(x) = F(xg). -/
@[simps! apply_apply]
def rightRegular : Representation A G (G → W) where
  toFun g := LinearMap.funLeft A W fun x ↦ x * g
  map_one' := by
    refine LinearMap.ext fun F ↦ funext fun x ↦ ?_
    exact congrArg F (mul_one x)
  map_mul' a b := by
    refine LinearMap.ext fun F ↦ funext fun x ↦ ?_
    exact congrArg F (mul_assoc x a b).symm

variable {A G W} (π : Representation A G W) (Γ K H : Subgroup G)

/-- The common eigenspace of the operators `π k`, `k ∈ K`, with eigenvalues `χ k`. -/
def levelSpace (χ : K →* A := 1) : Submodule A W where
  carrier := {v : W | ∀ k : K, π k v = χ k • v}
  zero_mem' := fun k ↦ (map_zero (π k)).trans (smul_zero (χ k)).symm
  add_mem' := fun {x y} hx hy k ↦ by simp only [map_add, smul_add, hx k, hy k]
  smul_mem' := fun c {x} hx k ↦ by simp only [map_smul, hx k, smul_smul, mul_comm c]

/-- The integral of `φ : G → W` over `G` for the measure with `vol K = 1`, meant for `φ` right
`K`-invariant: the sum of `φ` over chosen representatives of `G ⧸ K` (zero if the sum is
infinite). -/
def cosetIntegral (φ : G → W) : W := ∑ᶠ q : G ⧸ K, φ q.out

/-- For a function f on G, the operator ∑ f(g)π(g), summed over chosen representatives g of G/K
(zero if infinitely many terms are nonzero). On a vector fixed by K it is
`New.cosetIntegral` of `g ↦ f g • π g v` (`New.heckeFun_apply`). -/
def heckeFun (f : G → A) : Module.End A W := ∑ᶠ q : G ⧸ K, f q.out • π q.out

/-- The Hecke operator of the double coset KgK. -/
def heckeCoset (g : G) : Module.End A W := heckeFun π K ((doubleCoset g K K).indicator 1)

/-- The subgroup Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK. -/
def classAut (g : G) : Subgroup G := Γ ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom

/-- The set Γ\G/K of double cosets of a group G with respect to subgroups Γ and K. -/
abbrev DoubleCosets : Type _ := DoubleCoset.Quotient (Γ : Set G) K

variable {π Γ K H} {Δ : Type*} [Group Δ]

@[simp]
lemma mem_levelSpace {χ : K →* A} {v : W} : v ∈ levelSpace π K χ ↔ ∀ k : K, π k v = χ k • v :=
  .rfl

/-- An operator that commutes with all `π k` preserves every common eigenspace. -/
lemma map_mem_levelSpace_of_commute {χ : K →* A} {v : W} {a : W →ₗ[A] W}
    (hv : v ∈ levelSpace π K χ) (h_comm : ∀ k : K, Commute (π k) a) :
    a v ∈ levelSpace π K χ := by
  refine mem_levelSpace.2 fun k ↦ ?_
  have h_swap : π k (a v) = a (π k v) := by
    simpa only [Module.End.mul_apply] using DFunLike.congr_fun (h_comm k).eq v
  rw [h_swap, mem_levelSpace.1 hv k, map_smul]

@[simp]
lemma mem_classAut {g γ : G} : γ ∈ classAut Γ K g ↔ γ ∈ Γ ∧ g⁻¹ * γ * g ∈ K := by simp [classAut]

/-- If `r` is a system of representatives of the double cosets `e(Δ) \ G / K`, every `g` is
`e γ * r c * k` with `γ ∈ Δ`, `c` a double coset and `k ∈ K`. -/
lemma exists_eq_map_mul_rep_mul (e : Δ →* G) (K : Subgroup G)
    {r : DoubleCoset.Quotient (e.range : Set G) K → G}
    (hr : ∀ c : DoubleCoset.Quotient (e.range : Set G) (K : Set G),
      DoubleCoset.mk e.range K (r c) = c) (g : G) :
    ∃ (c : DoubleCoset.Quotient (e.range : Set G) (K : Set G)) (γ : Δ), ∃ k : K,
      g = e γ * r c * k := by
  refine ⟨DoubleCoset.mk e.range K g, ?_⟩
  obtain ⟨x, hx, k, hk, h_eq⟩ := DoubleCoset.eq.1 (hr (DoubleCoset.mk e.range K g))
  obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hx
  exact ⟨γ, ⟨k, hk⟩, h_eq⟩

/-- Let e : Δ → G be a homomorphism and r a system of representatives of e(Δ)\G/K, and let Δ act
freely at the point r(d)K of G/K. Then e(γ) r(d)K = r(c)K only for c = d and γ = 1. -/
lemma eq_and_eq_one_of_doubleCoset_rep {e : Δ →* G}
    {r : DoubleCoset.Quotient (e.range : Set G) K → G}
    (hr : ∀ c : DoubleCoset.Quotient (e.range : Set G) (K : Set G),
      DoubleCoset.mk e.range K (r c) = c)
    {c d : DoubleCoset.Quotient (e.range : Set G) (K : Set G)}
    (h_free : ∀ γ : Δ, (r d)⁻¹ * e γ * r d ∈ K → γ = 1) (γ : Δ) (hγ : (r c)⁻¹ * e γ * r d ∈ K) :
    c = d ∧ γ = 1 := by
  -- `e γ * r d = r c * k`, so `r d` and `r c` represent the same class
  have h_mk : DoubleCoset.mk e.range K (r c) = DoubleCoset.mk e.range K (r d) := by
    refine DoubleCoset.eq.2 ⟨(e γ)⁻¹, inv_mem ⟨γ, rfl⟩, (r c)⁻¹ * e γ * r d, hγ, ?_⟩
    group
  have h_cd : c = d := (hr c).symm.trans (h_mk.trans (hr d))
  subst h_cd
  exact ⟨rfl, h_free γ hγ⟩

/-- The class sum of f: the sum over the double cosets c in Γ\G/K of f(g_c)/#(Γ ∩ g_c K g_c⁻¹), g_c
a chosen representative. -/
def classSum [Module ℚ W] (Γ K : Subgroup G) (f : G → W) : W :=
  ∑ᶠ c : DoubleCoset.Quotient (Γ : Set G) K, (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ • f c.out

/-- The order of the stabiliser Γ ∩ gKg⁻¹ depends only on the double coset ΓgK. -/
lemma card_classAut_mul_mul {γ k : G} (hγ : γ ∈ Γ) (hk : k ∈ K) (g : G) :
    Nat.card (classAut Γ K (γ * g * k)) = Nat.card (classAut Γ K g) := by
  -- the stabiliser at `γ g k` is the conjugate by `γ` of the stabiliser at `g`
  have h_map : classAut Γ K (γ * g * k) =
      (classAut Γ K g).map (MulAut.conj γ).toMonoidHom := by
    ext δ
    have h_word : (γ * g * k)⁻¹ * δ * (γ * g * k) = k⁻¹ * (g⁻¹ * (γ⁻¹ * δ * γ) * g) * k := by
      group
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_classAut, mem_classAut, h_word,
      K.mul_mem_cancel_right hk, K.mul_mem_cancel_left (inv_mem hk),
      Γ.mul_mem_cancel_right hγ, Γ.mul_mem_cancel_left (inv_mem hγ)]
  rw [h_map]
  exact (Nat.card_congr
    (Subgroup.equivMapOfInjective _ _ (MulAut.conj γ).injective).toEquiv).symm

/-- For f left invariant under Γ and right invariant under K, the class sum can be computed with
any system of representatives r of Γ\G/K. -/
lemma classSum_eq_finsum_of_rep [Module ℚ W] {f : G → W}
    (hf_left : ∀ γ ∈ Γ, ∀ g : G, f (γ * g) = f g) (hf_right : ∀ k ∈ K, ∀ g : G, f (g * k) = f g)
    {r : DoubleCoset.Quotient (Γ : Set G) K → G}
    (hr : ∀ c : DoubleCoset.Quotient (Γ : Set G) K, DoubleCoset.mk Γ K (r c) = c) :
    classSum Γ K f = ∑ᶠ c : DoubleCoset.Quotient (Γ : Set G) K,
      (Nat.card (classAut Γ K (r c)) : ℚ)⁻¹ • f (r c) := by
  -- weight and value are both functions of the double coset
  have h_inv (g h : G) (h_eq : DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K h) :
      Nat.card (classAut Γ K h) = Nat.card (classAut Γ K g) ∧ f h = f g := by
    obtain ⟨γ, hγ, k, hk, rfl⟩ := DoubleCoset.eq.1 h_eq
    exact ⟨card_classAut_mul_mul hγ hk g, by rw [hf_right k hk, hf_left γ hγ]⟩
  refine finsum_congr fun c ↦ ?_
  obtain ⟨h_card, h_val⟩ := h_inv (r c) c.out ((hr c).trans (DoubleCoset.out_eq' c).symm)
  rw [h_card, h_val]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Open and compact subgroups of a topological group -/

/-- A function on a topological group that is invariant under right translation by all elements
of a neighbourhood of 1 is locally constant. -/
@[to_additive]
lemma isLocallyConstant_of_eventually_mul {X : Type*} {f : G → X}
    (h_fix : ∀ᶠ k : G in nhds 1, ∀ x : G, f (x * k) = f x) :
    IsLocallyConstant f := by
  obtain ⟨V, hV, hV_open, hV_one⟩ := mem_nhds_iff.1 h_fix
  refine (IsLocallyConstant.iff_exists_open f).2 fun x ↦
    ⟨(fun y ↦ x⁻¹ * y) ⁻¹' V, hV_open.preimage (continuous_const_mul _), by simpa using hV_one,
      fun y hy ↦ ?_⟩
  simpa using hV hy x

/-- For an open subgroup `H` of a topological group `G`, a compact subset `C` of `G` meets only
finitely many cosets `g H`. -/
lemma finite_quotient_image_of_isCompact (hH : IsOpen (H : Set G)) {C : Set G} (hC : IsCompact C) :
    ((↑) '' C : Set (G ⧸ H)).Finite := by
  classical
  -- finitely many translates `g H`, `g ∈ t`, cover `C`
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun g : G ↦ (fun x ↦ g⁻¹ * x) ⁻¹' (H : Set G))
    (fun g ↦ hH.preimage (continuous_const_mul _))
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, by simp⟩)
  refine (t.finite_toSet.image ((↑) : G → G ⧸ H)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg, hgx⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact ⟨g, hg, QuotientGroup.eq.2 hgx⟩

/-- For a compact subgroup `K` and an open subgroup `H` of a topological group, the index
`[K : H ∩ K]` is finite, so it is nonzero as a natural number. -/
@[to_additive relIndex_ne_zero_add]
lemma _root_.IsCompact.relIndex_ne_zero (hK : IsCompact (K : Set G))
    (hH : IsOpen (H : Set G)) : H.relIndex K ≠ 0 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h_fin : Finite (K ⧸ H.subgroupOf K) :=
    quotient_finite_of_isOpen (H.subgroupOf K) (hH.preimage continuous_subtype_val)
  exact Nat.card_pos.ne'

/-- For `K` compact, `H` open and `μ` left invariant, `[K : H ∩ K] · μ (H ∩ K) = μ K`. -/
@[to_additive]
lemma relIndex_mul_measure_inf (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G))
    [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    H.relIndex K * μ ↑(H ⊓ K) = μ K := by
  -- `K` is the disjoint union of the translates of `H ∩ K` by the representatives of the cosets
  have : Finite (K ⧸ H.subgroupOf K) := Nat.finite_of_card_ne_zero (hK.relIndex_ne_zero hH)
  have : Fintype (K ⧸ H.subgroupOf K) := Fintype.ofFinite _
  let T (q : K ⧸ H.subgroupOf K) : Set G := (fun x ↦ (q.out : G)⁻¹ * x) ⁻¹' ↑(H ⊓ K)
  have h_mem (q : K ⧸ H.subgroupOf K) (x : G) :
      x ∈ T q ↔ (q.out : G)⁻¹ * x ∈ H ∧ x ∈ K := by
    change (q.out : G)⁻¹ * x ∈ H ∧ (q.out : G)⁻¹ * x ∈ K ↔ _
    rw [K.mul_mem_cancel_left (inv_mem q.out.2)]
  have h_cover : (K : Set G) = ⋃ q, T q := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨h, h_out⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf K) ⟨x, hx⟩
      refine Set.mem_iUnion.2 ⟨((⟨x, hx⟩ : K) : K ⧸ H.subgroupOf K), (h_mem _ x).2 ⟨?_, hx⟩⟩
      have h_h : ((h : K) : G) ∈ H := Subgroup.mem_subgroupOf.1 h.2
      rw [h_out]
      simpa [mul_assoc] using inv_mem h_h
    · obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hx
      exact ((h_mem q x).1 hq).2
  have h_disj : Pairwise (Function.onFun Disjoint T) := by
    intro q q' h_ne
    refine Set.disjoint_left.2 fun x hx hx' ↦ h_ne ?_
    have h_quot : (q.out : G)⁻¹ * (q'.out : G) ∈ H := by
      simpa [mul_assoc] using mul_mem ((h_mem q x).1 hx).1 (inv_mem ((h_mem q' x).1 hx').1)
    rw [← q.out_eq', ← q'.out_eq']
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 h_quot)
  have h_meas : MeasurableSet (↑(H ⊓ K) : Set G) := by
    rw [Subgroup.coe_inf]
    exact (H.isClosed_of_isOpen hH).measurableSet.inter hK.measurableSet
  have h_card : H.relIndex K = Fintype.card (K ⧸ H.subgroupOf K) := Nat.card_eq_fintype_card
  rw [h_cover, measure_iUnion h_disj fun q ↦ h_meas.preimage (measurable_const_mul _),
    tsum_fintype, h_card]
  simp only [T, measure_preimage_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- For `K` compact of mass one, `H` open and `μ` left invariant, `H ∩ K` has mass
`1 / [K : H ∩ K]`. -/
@[to_additive measure_inter_eq_inv_relIndex_add]
lemma measure_inter_eq_inv_relIndex (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G))
    [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ : μ K = 1) : μ (H ∩ K) = (↑(H.relIndex K))⁻¹ := by
  have h_one := relIndex_mul_measure_inf hK hH μ
  rw [hμ, mul_comm, Subgroup.coe_inf] at h_one
  exact ENNReal.eq_inv_of_mul_eq_one_left h_one

end HeckeDefs

/-!
## The coset integral, and transport and composition of Hecke operators
-/

section HeckeBasic

open Set Function DoubleCoset QuotientGroup Finset

variable {A : Type*}
  {G W W' : Type*} [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {π : Representation A G W} (K K' : Subgroup G) {χ' : K' →* A} (f : G → A) {v : W}
  {G' : Type*} [Group G']

/-- The function f on G is nonzero at the chosen representatives of only finitely many cosets
gK. -/
abbrev HasFiniteCosets : Prop := (support fun q : G ⧸ K ↦ f q.out).Finite

/-- The function f on G is left and right K-invariant and supported on finitely many cosets gK. -/
abbrev IsHeckeFunction : Prop :=
  HasFiniteCosets K f ∧ ∀ᵉ (g : G) (k ∈ K), f (g * k) = f g ∧ f (k * g) = f g

variable {K K' f}

/-! ### The coset integral -/

/-- A right `K`-invariant function takes at the chosen representative of `g K` its value at `g`. -/
lemma apply_out_mk {X : Type*} {φ : G → X} (hφ : ∀ (g : G) (k : K), φ (g * k) = φ g) (g : G) :
    φ (g : G ⧸ K).out = φ g := by
  obtain ⟨k, hk⟩ := mk_out_eq_mul K g
  rw [hk, hφ]

/-- The coset integral is the sum over any finite system of representatives of distinct cosets that
covers the support. -/
lemma cosetIntegral_eq_sum {φ : G → W} (hφ : ∀ (g : G) (k : K), φ (g * k) = φ g) {ι : Type*}
    {s : Finset ι} {r : ι → G} (hr : InjOn (fun i : ι ↦ (r i : G ⧸ K)) (SetLike.coe s))
    (hs : ∀ g : G, φ g ≠ 0 → ∃ i ∈ s, (r i : G ⧸ K) = g) :
    cosetIntegral K φ = ∑ i ∈ s, φ (r i) := by
  classical
  have h_supp : support (fun q : G ⧸ K ↦ φ q.out) ⊆ s.image fun i ↦ (r i : G ⧸ K) := by
    intro q hq
    obtain ⟨i, hi, h_eq⟩ := hs q.out hq
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, h_eq.trans q.out_eq'⟩)
  rw [cosetIntegral, finsum_eq_sum_of_support_subset _ h_supp, sum_image hr]
  exact sum_congr rfl fun i _ ↦ apply_out_mk hφ (r i)

/-- Change of variables `g ↦ x g` in the coset integral. -/
lemma cosetIntegral_translate {φ : G → W} (hφ : ∀ (g : G) (k : K), φ (g * k) = φ g) (x : G) :
    cosetIntegral K (fun g ↦ φ (x * g)) = cosetIntegral K φ := by
  have h_point (q : G ⧸ K) : φ (x * q.out) = φ (MulAction.toPerm x q).out := by
    rw [← apply_out_mk hφ (x * q.out), ← smul_eq_mul, MulAction.Quotient.mk_smul_out,
      MulAction.toPerm_apply]
  unfold cosetIntegral
  rw [finsum_congr h_point]
  exact finsum_comp_equiv (MulAction.toPerm x) (f := fun q : G ⧸ K ↦ φ q.out)

/-- Change of variables along a surjection `a : G' → G` with `a⁻¹(K) = J`. -/
lemma cosetIntegral_comp {J : Subgroup G'} {φ : G → W} (a : G' →* G)
    (hφ : ∀ (g : G) (k : K), φ (g * k) = φ g) (ha : Surjective a)
    (hK : ∀ g : G', a g ∈ K ↔ g ∈ J) :
    cosetIntegral J (fun g ↦ φ (a g)) = cosetIntegral K φ := by
  have h_coset (x y : G') : (a x : G ⧸ K) = a y ↔ (x : G' ⧸ J) = y := by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul, hK]
  let e (q : G' ⧸ J) : G ⧸ K := (a q.out : G ⧸ K)
  have h_inj : Injective e := fun p q h ↦ by
    simpa only [QuotientGroup.out_eq'] using (h_coset _ _).1 h
  have h_surj : Surjective e := fun q ↦ by
    obtain ⟨x, hx⟩ := ha q.out
    refine ⟨(x : G' ⧸ J), ?_⟩
    have h_back : (a (x : G' ⧸ J).out : G ⧸ K) = a x :=
      (h_coset _ _).2 (QuotientGroup.out_eq' _)
    exact h_back.trans (by rw [hx]; exact q.out_eq')
  exact finsum_eq_of_bijective e ⟨h_inj, h_surj⟩ fun q ↦ (apply_out_mk hφ (a q.out)).symm

/-- The integrand `g ↦ f g • π g v` of a Hecke operator is right `K`-invariant. -/
lemma smul_apply_mul_right (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) (g : G) (k : K) :
    f (g * k) • π (g * k) v = f g • π g v := by
  have h_fix : π (k : G) v = v := by simpa using mem_levelSpace.1 hv k
  rw [hf, map_mul, Module.End.mul_apply, h_fix]

lemma finite_support_smul (h : HasFiniteCosets K f) (w : G → W) :
    (support fun q : G ⧸ K ↦ f q.out • w q.out).Finite :=
  h.subset fun q hq hf0 ↦ hq (by simp only [hf0, zero_smul])

/-- A Hecke operator applied to a vector is the coset integral of `g ↦ f g • π g v`. -/
lemma heckeFun_apply (h : HasFiniteCosets K f) (v : W) :
    heckeFun π K f v = cosetIntegral K fun g ↦ f g • π g v := by
  have h_ops : (support fun q : G ⧸ K ↦ f q.out • π q.out).Finite :=
    h.subset fun q hq hf0 ↦ hq (by simp only [hf0, zero_smul])
  exact (LinearMap.applyₗ (R := A) v).toAddMonoidHom.map_finsum h_ops

/-- If `f` lives on finitely many cosets, its operator is the finite sum over those cosets. -/
lemma heckeFun_eq_sum_toFinset (h : HasFiniteCosets K f) (v : W) :
    heckeFun π K f v = ∑ q ∈ h.toFinset, f q.out • π q.out v := by
  rw [heckeFun_apply h]
  refine finsum_eq_sum_of_support_subset _ fun q hq ↦ ?_
  rw [Set.Finite.coe_toFinset]
  intro hf0
  exact hq (by simp only [hf0, zero_smul])

/-- A linear map that intertwines `π g` and `π' g` at `v` intertwines the Hecke operators. -/
lemma map_heckeFun (L : W →ₗ[A] W') (h : HasFiniteCosets K f)
    {π' : Representation A G W'} (hL : ∀ g : G, L (π g v) = π' g (L v)) :
    L (heckeFun π K f v) = heckeFun π' K f (L v) := by
  have h_point (q : G ⧸ K) : L (f q.out • π q.out v) = f q.out • π' q.out (L v) := by
    rw [map_smul, hL]
  rw [heckeFun_apply h, heckeFun_apply h, cosetIntegral, cosetIntegral, ← finsum_congr h_point]
  exact L.toAddMonoidHom.map_finsum (finite_support_smul h fun g ↦ π g v)

lemma levelSpace_anti (hK : K ≤ K') : levelSpace π K' ≤ levelSpace π K := by
  intro v hv
  refine mem_levelSpace.2 fun k ↦ ?_
  simpa using mem_levelSpace.1 hv (Subgroup.inclusion hK k)

/-- For a compact open subgroup K of a topological group G and g in G, the indicator function of KgK
is K-invariant on both sides and supported on finitely many left cosets of K. -/
lemma isHeckeFunction_doubleCoset [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsOpen (K : Set G)) [CompactSpace K] (g : G) :
    IsHeckeFunction K (indicator (doubleCoset g K K) (1 : G → A)) := by
  classical
  have h_K : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 inferInstance
  have h_D : IsCompact (doubleCoset g K K) := (h_K.mul isCompact_singleton).mul h_K
  have h_stable (y a b : G) (ha : a ∈ K) (hb : b ∈ K) (hy : y ∈ doubleCoset g K K) :
      a * y * b ∈ doubleCoset g K K := by
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_doubleCoset.1 hy
    exact mem_doubleCoset.2 ⟨a * x, mul_mem ha hx, z * b, mul_mem hz hb, by group⟩
  have h_iff (y a b : G) (ha : a ∈ K) (hb : b ∈ K) :
      a * y * b ∈ doubleCoset g K K ↔ y ∈ doubleCoset g K K := by
    refine ⟨fun h ↦ ?_, h_stable y a b ha hb⟩
    have h' := h_stable _ a⁻¹ b⁻¹ (inv_mem ha) (inv_mem hb) h
    simpa [mul_assoc] using h'
  have h_val (y z : G) (h : y ∈ doubleCoset g K K ↔ z ∈ doubleCoset g K K) :
      indicator (doubleCoset g K K) (1 : G → A) y =
        indicator (doubleCoset g K K) (1 : G → A) z := by
    simp only [Set.indicator_apply, Pi.one_apply, h]
  refine ⟨(finite_quotient_image_of_isCompact hK h_D).subset fun q hq ↦ ?_,
    fun x k hk ↦ ⟨h_val _ _ ?_, h_val _ _ ?_⟩⟩
  · exact ⟨q.out, Set.mem_of_indicator_ne_zero hq, q.out_eq'⟩
  · simpa using h_iff x 1 k (one_mem K) hk
  · simpa using h_iff x k 1 hk (one_mem K)

/-- Any representatives serve. Let `f (g * k) = f g` for `k ∈ K`, and let `v` be fixed by `K`.
Suppose the cosets `r i • K`, `i ∈ s`, are distinct and cover the support of `f`. Then (a) `f` lives
on finitely many cosets, and (b) its operator sends `v` to `∑ i ∈ s, f (r i) • π (r i) v`. -/
lemma heckeFun_eq_sum (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) {ι : Type*} {s : Finset ι} {r : ι → G}
    (hr : InjOn (fun i : ι ↦ (r i : G ⧸ K)) (SetLike.coe s))
    (hs : ∀ g : G, f g ≠ 0 → ∃ i ∈ s, (r i : G ⧸ K) = g) :
    HasFiniteCosets K f ∧ heckeFun π K f v = ∑ i ∈ s, f (r i) • π (r i) v := by
  classical
  have h_fin : HasFiniteCosets K f := by
    refine (s.finite_toSet.image fun i ↦ (r i : G ⧸ K)).subset fun q hq ↦ ?_
    obtain ⟨i, hi, h_eq⟩ := hs q.out hq
    exact ⟨i, hi, h_eq.trans q.out_eq'⟩
  refine ⟨h_fin, ?_⟩
  rw [heckeFun_apply h_fin]
  refine cosetIntegral_eq_sum (smul_apply_mul_right hf hv) hr fun g hg ↦ hs g fun h0 ↦ hg ?_
  rw [h0, zero_smul]

/-- Let f(gk) = f(g) for k ∈ K, let v be fixed by K, and let θ : G' → G induce an injection
G'/J → G/K covering the support of f. Suppose f(θ x) = 0 for the chosen representative x of every
coset outside a finite set s. Then f lives on finitely many cosets, and its operator sends v to
∑ f(θ x)π(θ x)v, over the representatives x of the cosets in s. -/
lemma heckeFun_eq_sum_pullback {J : Subgroup G'} (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) (s : Finset (G' ⧸ J)) (θ : G' → G)
    (hθ : ∀ g : G, f g ≠ 0 → ∃ x : G', (θ x : G ⧸ K) = g)
    (h_inj : ∀ a b : G', (θ a)⁻¹ * θ b ∈ K ↔ a⁻¹ * b ∈ J)
    (hs : ∀ q : G' ⧸ J, q ∉ s → f (θ q.out) = 0) :
    HasFiniteCosets K f ∧ heckeFun π K f v = ∑ q ∈ s, f (θ q.out) • π (θ q.out) v := by
  have h_coset (a b : G') : (θ a : G ⧸ K) = θ b ↔ (a : G' ⧸ J) = b := by
    rw [QuotientGroup.eq, QuotientGroup.eq, h_inj]
  refine heckeFun_eq_sum hf hv (r := fun q : G' ⧸ J ↦ θ q.out) (fun p _ q _ h ↦ ?_) fun g hg ↦ ?_
  · simpa only [QuotientGroup.out_eq'] using (h_coset _ _).1 h
  obtain ⟨x, hx⟩ := hθ g hg
  have h_rep : (θ (x : G' ⧸ J).out : G ⧸ K) = g :=
    ((h_coset _ _).2 (QuotientGroup.out_eq' _)).trans hx
  have h_val : f (θ (x : G' ⧸ J).out) = f g := by
    rw [← apply_out_mk hf (θ (x : G' ⧸ J).out), h_rep, apply_out_mk hf]
  refine ⟨(x : G' ⧸ J), ?_, h_rep⟩
  by_contra h_not
  exact hg (h_val.symm.trans (hs _ h_not))

/-- Let the homomorphism a : G' → G be surjective with a⁻¹(K) = J. Let f(gk) = f(g) and π(k)v = v
for k ∈ K, and let F = f∘a be nonzero on finitely many cosets gJ. If ρ(g)v = π(a(g))v for all g,
then the operator of F in ρ and the operator of f in π send v to the same vector. -/
lemma heckeFun_comp {J : Subgroup G'} {F : G' → A} (a : G' →* G)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g) (hv : v ∈ levelSpace (A := A) π K)
    (hF : HasFiniteCosets J F) (ha : Surjective a) (hK : ∀ g : G', a g ∈ K ↔ g ∈ J)
    {ρ : Representation A G' W} (hρ : ∀ g : G', ρ g v = π (a g) v)
    (hF_eq : ∀ g : G', F g = f (a g)) :
    heckeFun ρ J F v = heckeFun π K f v := by
  have h_fin : HasFiniteCosets K f := by
    refine (hF.image fun p : G' ⧸ J ↦ (a p.out : G ⧸ K)).subset fun q hq ↦ ?_
    obtain ⟨x, hx⟩ := ha q.out
    have h_J (k : J) : a (k : G') ∈ K := (hK _).2 k.2
    obtain ⟨k, hk⟩ := mk_out_eq_mul J x
    have h_q : (a (x : G' ⧸ J).out : G ⧸ K) = q := by
      rw [hk, map_mul, QuotientGroup.mk_mul_of_mem _ (h_J k), hx]
      exact q.out_eq'
    refine ⟨(x : G' ⧸ J), ?_, h_q⟩
    change F (x : G' ⧸ J).out ≠ 0
    rw [hF_eq, ← apply_out_mk hf (a _), h_q]
    exact hq
  have h_point : (fun g ↦ F g • ρ g v) = fun g ↦ (fun y ↦ f y • π y v) (a g) :=
    funext fun g ↦ by rw [hF_eq, hρ]
  rw [heckeFun_apply hF, heckeFun_apply h_fin, h_point]
  exact cosetIntegral_comp (φ := fun y ↦ f y • π y v) a (smul_apply_mul_right hf hv) ha hK

/-- Let `f (g * k) = f g` for `k ∈ K`. If `f` lives on finitely many cosets `g K`, so does its left
translate `g ↦ f (x⁻¹ * g)`. -/
lemma HasFiniteCosets.comp_inv_mul (hf_fin : HasFiniteCosets K f)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g) (x : G) :
    HasFiniteCosets K (fun g : G ↦ f (x⁻¹ * g)) := by
  refine (hf_fin.image fun p : G ⧸ K ↦ x • p).subset fun q hq ↦ ?_
  refine ⟨x⁻¹ • q, ?_, smul_inv_smul x q⟩
  have h_q : ((x⁻¹ * q.out : G) : G ⧸ K) = x⁻¹ • q := by
    rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  change f (x⁻¹ • q).out ≠ 0
  rw [← h_q, apply_out_mk hf]
  exact hq

/-- Let `f (g * k) = f g` for `k ∈ K`, let `f` live on finitely many cosets, and let `v` be fixed by
`K`. The operator of the left translate `g ↦ f (x⁻¹ * g)` sends `v` to `π x` of the image of `v`
under the operator of `f`. -/
lemma heckeFun_comp_inv_mul (hf_fin : HasFiniteCosets K f)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g) (hv : v ∈ levelSpace (A := A) π K) (x : G) :
    heckeFun π K (fun g : G ↦ f (x⁻¹ * g)) v = π x (heckeFun π K f v) := by
  -- substitute `g = x y`
  let χ (y : G) : W := f y • π (x * y) v
  have hχ (y : G) (k : K) : χ (y * k) = χ y := by
    have h_fix : π (k : G) v = v := by simpa using mem_levelSpace.1 hv k
    simp only [χ, hf, ← mul_assoc x, map_mul π (x * y), Module.End.mul_apply, h_fix]
  have h_point : (fun g ↦ f (x⁻¹ * g) • π g v) = fun g ↦ χ (x⁻¹ * g) :=
    funext fun g ↦ by simp only [χ, mul_inv_cancel_left]
  have h_pull : χ = fun y ↦ π x (f y • π y v) :=
    funext fun y ↦ by simp only [χ, map_smul, map_mul, Module.End.mul_apply]
  rw [heckeFun_apply (hf_fin.comp_inv_mul hf x), h_point, cosetIntegral_translate hχ x⁻¹,
    heckeFun_apply hf_fin, h_pull]
  exact ((π x).toAddMonoidHom.map_finsum (finite_support_smul hf_fin fun g ↦ π g v)).symm

/-- Let `f` and `f'` live on finitely many cosets `g K`, let `f` be right `K`-invariant, and let `v`
be fixed by `K`. Applying the operator of `f` and then that of `f'` to `v` is the same as applying
the operator of the convolution of `f'` and `f`. -/
lemma heckeFun_heckeFun (hf_fin : HasFiniteCosets K f) (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) {f' : G → A} (h' : HasFiniteCosets K f') :
    heckeFun π K f' (heckeFun π K f v) =
      heckeFun π K (fun x : G ↦ ∑ q ∈ h'.toFinset, f' q.out * f (q.out⁻¹ * x)) v := by
  classical
  let F (x : G) : A := ∑ q ∈ h'.toFinset, f' q.out * f (q.out⁻¹ * x)
  have h_tr (y : G) : HasFiniteCosets K (fun x ↦ f (y⁻¹ * x)) := hf_fin.comp_inv_mul hf y
  have hF : HasFiniteCosets K F := by
    refine (h'.toFinset.finite_toSet.biUnion fun q _ ↦ h_tr q.out).subset fun p hp ↦ ?_
    obtain ⟨q, hq, h_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    exact Set.mem_biUnion hq (right_ne_zero_of_mul h_ne)
  -- Fubini for the two finite sums
  have h_rhs : heckeFun π K F v =
      ∑ q ∈ h'.toFinset, f' q.out • heckeFun π K (fun x ↦ f (q.out⁻¹ * x)) v := by
    have h_point (p : G ⧸ K) : F p.out • π p.out v =
        ∑ q ∈ h'.toFinset, f' q.out • (f (q.out⁻¹ * p.out) • π p.out v) := by
      simp only [F, Finset.sum_smul, mul_smul]
    have h_term (q : G ⧸ K) :
        (support fun p : G ⧸ K ↦ f (q.out⁻¹ * p.out) • π p.out v).Finite :=
      finite_support_smul (h_tr q.out) fun g ↦ π g v
    rw [heckeFun_apply hF, cosetIntegral, finsum_congr h_point,
      finsum_sum_comm h'.toFinset
        (fun p q ↦ f' q.out • (f (q.out⁻¹ * p.out) • π p.out v))
        (fun q _ ↦ (h_term q).subset fun p hp h0 ↦ hp (by simp only [h0, smul_zero]))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [heckeFun_apply (h_tr q.out), cosetIntegral]
    exact (smul_finsum' _ (h_term q)).symm
  change _ = heckeFun π K F v
  rw [h_rhs, heckeFun_eq_sum_toFinset h']
  exact Finset.sum_congr rfl fun q _ ↦ by rw [heckeFun_comp_inv_mul hf_fin hf hv]

/-- Let `f` live on finitely many cosets `g K` with `f (g * k) = f g` for `k ∈ K` and
`χ' k * f (k * g) = f g` for `k ∈ K'`. The operator of `f` sends a vector fixed by `K` into the
level space of `(K', χ')`. -/
lemma heckeFun_mem_levelSpace (hf_fin : HasFiniteCosets K f)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hf_left : ∀ (g : G) (k : K'), χ' k * f (k * g) = f g)
    (hv : v ∈ levelSpace (A := A) π K) :
    heckeFun π K f v ∈ levelSpace π K' χ' := by
  refine mem_levelSpace.2 fun k ↦ ?_
  have h_scale (g : G) : f ((k : G)⁻¹ * g) = χ' k * f g := by
    have h := hf_left ((k : G)⁻¹ * g) k
    rw [mul_inv_cancel_left] at h
    exact h.symm
  have h_point (p : G ⧸ K) : f ((k : G)⁻¹ * p.out) • π p.out v = χ' k • (f p.out • π p.out v) := by
    rw [h_scale, mul_smul]
  rw [← heckeFun_comp_inv_mul hf_fin hf hv k, heckeFun_apply (hf_fin.comp_inv_mul hf k),
    heckeFun_apply hf_fin, cosetIntegral, cosetIntegral, finsum_congr h_point]
  exact (smul_finsum' _ (finite_support_smul hf_fin fun g ↦ π g v)).symm

/-- The operator of a `K`-bi-invariant function on finitely many cosets preserves the space of
vectors fixed by `K`. -/
lemma IsHeckeFunction.heckeFun_mem (hv : v ∈ levelSpace (A := A) π K) (hb : IsHeckeFunction K f) :
    heckeFun π K f v ∈ levelSpace π K :=
  heckeFun_mem_levelSpace (χ' := 1) hb.1 (fun g k ↦ (hb.2 g k k.2).1)
    (fun g k ↦ by rw [MonoidHom.one_apply, one_mul, (hb.2 g k k.2).2]) hv

end HeckeBasic

end New

end
