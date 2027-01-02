import Lib.Base

/-!
# Places, decomposition, Frobenius and inertia

Model. `Ω` is the set of complex numbers that are algebraic over `ℚ`. An element of a Galois group
`Γ` is a permutation of algebraic numbers respecting sums and products. A place of `Ω` is a
valuation subring `A`: "divisibility by a prime", with `A x ≤ 1` meaning `x ∈ A` and `A x < 1`
meaning that the prime divides `x`. A Frobenius element is the congruence `σ x ≡ x ^ q`, and
inertia is the case `q = 1`.
-/

noncomputable section

open NumberField Pointwise MulAction Units MulSemiringAction ValuationSubring SetLike

namespace New

/-- The algebraic numbers: the complex numbers that are roots of a non-zero rational polynomial. -/
def Ω : Type := ↥(algebraicClosure ℚ ℂ)
  deriving Field, CharZero

instance : IsAlgClosed Ω :=
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)

/-- An algebraic number as a complex number. -/
def Ω.toComplex : Ω →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom

lemma Ω.toComplex_injective : Function.Injective Ω.toComplex := Ω.toComplex.injective

/-- Every element of `Ω` is a root of a non-zero rational polynomial. -/
instance : Algebra.IsAlgebraic ℚ Ω :=
  ⟨fun x ↦ (isAlgebraic_algHom_iff Ω.toComplex.toRatAlgHom Ω.toComplex_injective).mp
    (mem_algebraicClosure_iff.mp (show ↥(algebraicClosure ℚ ℂ) from x).2)⟩

/-- The places of the algebraic numbers. -/
abbrev ClosurePlace : Type := ValuationSubring Ω

/-- `c` is a complex conjugation: under some embedding `j : Ω → ℂ` it is `z ↦ conj z`. -/
def IsComplexConj {Γ : Type*} [SMul Γ Ω] (c : Γ) : Prop :=
  ∃ j : Ω →+* ℂ, ∀ x : Ω, j (c • x) = star (j x)

/-- An element acting on algebraic numbers as conjugation of complex numbers is a complex
conjugation. -/
lemma isComplexConj_of_toComplex {Γ : Type*} [SMul Γ Ω] {c : Γ}
    (h : ∀ x : Ω, Ω.toComplex (c • x) = star (Ω.toComplex x)) : IsComplexConj c :=
  ⟨Ω.toComplex, h⟩

variable (O Γ : Type*)
  (K Ω : outParam Type*) [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
  (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]

/-- The non-zero elements of `Ω` under multiplication, written additively, with the discrete
topology. -/
abbrev DiscreteUnits : Type _ := Additive Ωˣ

instance : TopologicalSpace (DiscreteUnits Ω) := ⊥

instance : DiscreteTopology (DiscreteUnits Ω) := ⟨rfl⟩

/-! ### Profinite and local Galois groups -/

/-- The profinite group `Γ` is the Galois group of `Ω / K`: each number is fixed by an open
subgroup, so closeness of two elements means agreement on a finite set of numbers. -/
class IsProGalois [TopologicalSpace Γ] extends IsGaloisGroup Γ K Ω, IsGalois K Ω,
  IsTopologicalGroup Γ, CompactSpace Γ, TotallyDisconnectedSpace Γ where
  /-- The stabiliser of every element of `Ω` is open in `Γ`. -/
  isOpen_stabilizer (x : Ω) : IsOpen (stabilizer Γ x : Set Γ)

/-- A place `A` of `Ω` is read as its valuation: `A x`. -/
scoped instance : CoeFun (ValuationSubring Ω) (Ω → ·.ValueGroup) := ⟨(·.valuation)⟩

variable {Ω} (A : ValuationSubring Ω)

/-- The decomposition group of `A`: the elements of `Γ` mapping `A` onto itself. -/
abbrev decompGroup : Subgroup Γ := stabilizer Γ A

/-- The value at `A` of a number `x` of the base field. -/
abbrev valuationVia (x : K) : A.ValueGroup := A (algebraMap K Ω x)

/-- The valuation subring `A ∩ K` of `K`. -/
abbrev valRingBelow : ValuationSubring K := (A.valuation.comap (algebraMap K Ω)).valuationSubring

/-- `Γ = Gal(Ω/K)` with `Ω` algebraically closed of characteristic `0` stabilises `A`, and `A ∩ K`
is a discrete valuation ring with finite residue field. The field `K` need not be complete. -/
class IsLocalGalois (A : outParam (ValuationSubring Ω))
    [TopologicalSpace Γ] extends IsProGalois Γ K Ω, IsAlgClosed Ω, CharZero Ω where
  /-- Every element of `Γ` maps the valuation ring `A` to itself. -/
  mem_decompGroup (g : Γ) : g ∈ decompGroup Γ A
  /-- The valuation ring of `K` under `A` is a discrete valuation ring. -/
  isDiscreteValuationRing : IsDiscreteValuationRing (valRingBelow K A)
  /-- The residue field of the valuation ring of `K` under `A` is finite. -/
  finite_residue : Finite (IsLocalRing.ResidueField (valRingBelow K A))

variable {Γ K} (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-- The action of `Γ` on the non-zero elements of `Ω`, as a `ℤ`-linear representation. -/
def unitsRep : Representation ℤ Γ (DiscreteUnits Ω) :=
  letI : MulDistribMulAction Γ Ωˣ := mulDistribMulActionRight
  Representation.ofMulDistribMulAction Γ Ωˣ

/-! ### Frobenius elements, places and inertia -/

/-- `σ` preserves `A` and `σ x ≡ x ^ q` modulo the prime of `A` for all `x ∈ A`. With `q` the size
of the residue field of the base this is a Frobenius element; `q = 1` is inertia. -/
def IsFrob (q : ℕ) (σ : Γ) : Prop :=
  σ ∈ decompGroup Γ A ∧ ∀ x : Ω, A.valuation x ≤ 1 → A.valuation (σ • x - x ^ q) < 1

/-- `A` lies over the prime `v` of `K`: an integer of `K` is divisible by the prime of `A` exactly
when it lies in `v`. -/
def IsPlaceOver : Prop := ∀ x : 𝓞 K, A.valuation (algebraMap K Ω x) < 1 ↔ x ∈ v.asIdeal

end New

namespace New

variable (O : Type*) {Γ : Type*} {K Ω : outParam Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (l : ℕ) [Fact l.Prime] [CommRing O] [Algebra ℤ_[l] O]
  {A : ValuationSubring Ω} {q : ℕ} {σ τ g : Γ}
  {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω']
  {φ : Γ' → Γ} {j : Ω →+* Ω'} {A' : ValuationSubring Ω'} {q' : ℕ}

lemma IsFrob.mem_decompGroup (h : IsFrob A q σ) : σ ∈ decompGroup Γ A := h.left

/-- A Frobenius element for `q` sends each `x` of `A` to `x ^ q` modulo the prime of `A`. -/
lemma IsFrob.valuation_sub_pow_lt_one (h : IsFrob A q σ) {x : Ω} (hx : A.valuation x ≤ 1) :
    A.valuation (σ • x - x ^ q) < 1 :=
  h.right x hx

lemma mem_decompGroup_iff : σ ∈ decompGroup Γ A ↔ ∀ x : Ω, σ • x ∈ A ↔ x ∈ A := by
  change σ • A = A ↔ _
  constructor
  · intro h x
    conv_lhs => rw [← h]
    exact ValuationSubring.smul_mem_pointwise_smul_iff
  · intro h
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h (σ⁻¹ • x), smul_inv_smul]

lemma smul_eq_comap : g • A = A.comap (toRingHom Γ Ω g⁻¹) := by
  ext x
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

lemma conj_mem_decompGroup_smul (hσ : σ ∈ decompGroup Γ A) :
    g * σ * g⁻¹ ∈ decompGroup Γ (g • A) := by
  change (g * σ * g⁻¹) • g • A = g • A
  rw [← mul_smul, _root_.inv_mul_cancel_right, mul_smul, show σ • A = A from hσ]

lemma isEquiv_comap : (comap A' j).valuation.IsEquiv (A'.valuation.comap j) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  ext x
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]

lemma comap_apply_lt_one_iff {x : Ω} : (comap A' j) x < 1 ↔ A' (j x) < 1 :=
  isEquiv_comap.lt_one_iff_lt_one

/-- Moving both the place and the number by `g` does not change divisibility by the prime: the
prime of `A` consists of `0` and the `x` with `x⁻¹ ∉ A`. -/
lemma smul_apply_smul_lt_one_iff (g : Γ) {x : Ω} : (g • A) (g • x) < 1 ↔ A x < 1 := by
  have h_inv : (g • x)⁻¹ = g • x⁻¹ := (map_inv₀ (toRingHom Γ Ω g) x).symm
  change (g • A).valuation (g • x) < 1 ↔ A.valuation x < 1
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, h_inv,
    ValuationSubring.smul_mem_pointwise_smul_iff, smul_eq_zero_iff_eq]

/-- If `j (φ g • x) = g • j x`, then `φ` carries the decomposition group of `A'` into that of the
pulled-back place. -/
lemma decompGroup.map (h_equivariant : ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x)
    {A' : ValuationSubring Ω'} {s : Γ'} (hs : s ∈ decompGroup Γ' A') :
    φ s ∈ decompGroup Γ (A'.comap j) := by
  refine mem_decompGroup_iff.mpr fun x ↦ ?_
  have h := mem_decompGroup_iff.mp hs (j x)
  rwa [← h_equivariant s x] at h

/-- If `j (φ g • x) = g • j x`, then `φ` carries Frobenius elements at `A'` to Frobenius elements at
the pulled-back place. -/
lemma IsFrob.map (h_equivariant : ∀ (g : Γ') (x : Ω), j (φ g • x) = g • j x)
    {A' : ValuationSubring Ω'} {s : Γ'} (hs_frob : IsFrob A' q s) :
    IsFrob (A'.comap j) q (φ s) := by
  refine ⟨decompGroup.map h_equivariant hs_frob.mem_decompGroup, fun x hx ↦ ?_⟩
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap,
    ← ValuationSubring.valuation_le_one_iff] at hx
  refine comap_apply_lt_one_iff.mpr ?_
  rw [map_sub, map_pow, h_equivariant]
  exact hs_frob.valuation_sub_pow_lt_one hx

/-! ### The calculus of Frobenius elements -/

/-- Conjugating a Frobenius element by `g` gives one at `g • A`. -/
lemma IsFrob.conj (h : IsFrob A q σ) (g : Γ) : IsFrob (g • A) q (g * σ * g⁻¹) := by
  refine ⟨conj_mem_decompGroup_smul h.mem_decompGroup, fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : Ω, g • y = x := ⟨g⁻¹ • x, smul_inv_smul g x⟩
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.smul_mem_pointwise_smul_iff,
    ← ValuationSubring.valuation_le_one_iff] at hx
  have h_move : (g * σ * g⁻¹) • g • y - (g • y) ^ q = g • (σ • y - y ^ q) := by
    rw [mul_smul, mul_smul, inv_smul_smul, ← smul_pow', ← smul_sub]
  rw [h_move]
  exact (smul_apply_smul_lt_one_iff g).mpr (h.valuation_sub_pow_lt_one hx)

/-- Frobenius exponents multiply: if `σ` is one for `q`, then `σ τ` is one for `q q'` exactly when
`τ` is one for `q'`. -/
lemma IsFrob.mul_iff (h : IsFrob A q σ) : IsFrob A (q * q') (σ * τ) ↔ IsFrob A q' τ := by
  have h_prime (z : Ω) : A.valuation (σ • z) < 1 ↔ A.valuation z < 1 := by
    have h_move := smul_apply_smul_lt_one_iff (A := A) σ (x := z)
    rwa [show σ • A = A from h.mem_decompGroup] at h_move
  refine and_congr (Subgroup.mul_mem_cancel_left _ h.mem_decompGroup)
    (forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_)
  have h_err : A.valuation (σ • x ^ q' - (x ^ q') ^ q) < 1 := by
    refine h.valuation_sub_pow_lt_one ?_
    rw [map_pow]
    exact pow_le_one' hx q'
  have h_split : (σ * τ) • x - x ^ (q * q') =
      σ • (τ • x - x ^ q') + (σ • x ^ q' - (x ^ q') ^ q) := by
    rw [mul_smul, smul_sub, ← pow_mul, mul_comm q' q]
    ring
  rw [h_split, ← h_prime (τ • x - x ^ q')]
  refine ⟨fun h_sum ↦ ?_, fun h_one ↦ A.valuation.map_add_lt h_one h_err⟩
  have h_diff := A.valuation.map_sub_lt h_sum h_err
  rwa [add_sub_cancel_right] at h_diff

lemma isFrob_one_one : IsFrob A 1 (1 : Γ) := by
  refine ⟨one_mem _, fun x _ ↦ ?_⟩
  rw [one_smul, pow_one, sub_self, map_zero]
  exact zero_lt_one

lemma IsFrob.pow (h : IsFrob A q σ) (n : ℕ) : IsFrob A (q ^ n) (σ ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact isFrob_one_one
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact h.mul_iff.mpr ih

variable (Γ A) in
/-- The inertia group of `A`: the Frobenius elements for `q = 1`. -/
def inertiaGroup : Subgroup Γ where
  carrier := {σ : Γ | IsFrob A 1 σ}
  one_mem' := isFrob_one_one
  mul_mem' hσ hτ := (IsFrob.mul_iff (q' := 1) hσ).mpr hτ
  inv_mem' {σ} hσ := (IsFrob.mul_iff (q' := 1) hσ).mp (by
    rw [_root_.mul_inv_cancel]
    exact isFrob_one_one)

lemma mem_inertiaGroup_iff : σ ∈ inertiaGroup Γ A ↔ IsFrob A 1 σ := Iff.rfl

/-- Two Frobenius elements for the same `q` differ by inertia. -/
lemma IsFrob.inv_mul_mem_inertiaGroup (h : IsFrob A q σ) (hτ : IsFrob A q τ) :
    σ⁻¹ * τ ∈ inertiaGroup Γ A :=
  (IsFrob.mul_iff (q' := 1) h).mp (by rwa [_root_.mul_inv_cancel_left, mul_one])

variable (Ω)

/-- The `l`-adic cyclotomic character: `σ ζ = ζ ^ χ(σ)` on roots of unity of `l`-power order. -/
def cyclotomicChar : Γ →* ℤ_[l]ˣ := (cyclotomicCharacter Ω l).comp (toRingAut Γ Ω)

/-- The `l`-adic cyclotomic character with values in `Oˣ`, for a `ℤ_l`-algebra `O`. -/
abbrev cyclotomicCharIn : Γ →* Oˣ := (map (algebraMap ℤ_[l] O).toMonoidHom).comp
  (cyclotomicChar (Γ := Γ) Ω l)

end New

end
