import Lib.ClassField.Places.GaloisDefs

/-!
# Cocycles as explicit functions: `H²`, the carry class, local class field theory, counting

Model. A cocycle is a function of one or two group elements with values in a discrete module,
satisfying a linear identity; `H²` is the quotient of one explicit space of functions by another.
`ℚ/ℤ` is the interval `[0, 1)` with addition modulo `1`: the digit carried in `a + b` is a
2-cocycle, and multiplied by an invariant vector it gives the class of `(χ, w)`. Restriction is
composition of functions, and counting along exact sequences is counting fibres of linear maps.
-/

noncomputable section

/-! ## Cocycles, `H²` and compatible pairs -/

namespace New

open Submodule DistribMulAction

variable {R G M H N : Type*} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M]
  [Module R M] [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)
  [Group H] [TopologicalSpace H] [AddCommGroup N] [Module R N] [TopologicalSpace N]
  [DiscreteTopology N] {ρ' : Representation R H N} (φ : H →ₜ* G) (u : M →ₗ[R] N)
  (h : ∀ (g : H) (m : M), u (ρ (φ g) m) = ρ' g (u m) := by bound)

/-- On a discrete module every scalar acts continuously. -/
instance (priority := 100) : ContinuousConstSMul R M :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- Continuous 1-cocycles: `f (g h) = f g + g · f h`. -/
def Z1 : Submodule R (G → M) where
  carrier := {f : G → M | Continuous f ∧ ∀ g h : G, f (g * h) = f g + ρ g (f h)}
  zero_mem' := ⟨continuous_const, fun g h ↦ by
    show (0 : M) = 0 + ρ g 0
    rw [map_zero, add_zero]⟩
  add_mem' {f f'} hf hf' := ⟨hf.1.add hf'.1, fun g h ↦ by
    show f (g * h) + f' (g * h) = (f g + f' g) + ρ g (f h + f' h)
    rw [hf.2, hf'.2, map_add]
    abel⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun g h ↦ by
    show c • f (g * h) = c • f g + ρ g (c • f h)
    rw [hf.2, _root_.smul_add, map_smul]⟩

/-- The coboundary in degree 0: `m ↦ (g ↦ g · m - m)`. -/
abbrev coboundaryMap : M →ₗ[R] G → M := LinearMap.pi fun g ↦ ρ g - LinearMap.id

/-- Continuous 2-cocycles. -/
def Z2 : Submodule R (G × G → M) where
  carrier := {f : G × G → M | Continuous f ∧
    ∀ g h k : G, f (g * h, k) = f (g, h * k) - f (g, h) + ρ g (f (h, k))}
  zero_mem' := ⟨continuous_const, fun g h k ↦ by
    show (0 : M) = 0 - 0 + ρ g 0
    rw [map_zero, sub_zero, add_zero]⟩
  add_mem' {f f'} hf hf' := ⟨hf.1.add hf'.1, fun g h k ↦ by
    show f (g * h, k) + f' (g * h, k) = (f (g, h * k) + f' (g, h * k)) -
      (f (g, h) + f' (g, h)) + ρ g (f (h, k) + f' (h, k))
    rw [hf.2, hf'.2, map_add]
    abel⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun g h k ↦ by
    show c • f (g * h, k) = c • f (g, h * k) - c • f (g, h) + ρ g (c • f (h, k))
    rw [hf.2, map_smul, _root_.smul_add, smul_sub]⟩

/-- 2-coboundaries: `(g, h) ↦ g · c h - c (g h) + c g` for continuous `c`. -/
def B2 : Submodule R (G × G → M) where
  carrier := {f : G × G → M | ∃ c : G → M,
    Continuous c ∧ ∀ g h : G, f (g, h) = ρ g (c h) - c (g * h) + c g}
  zero_mem' := ⟨fun _ ↦ 0, continuous_const, fun g h ↦ by
    show (0 : M) = ρ g 0 - 0 + 0
    rw [map_zero, sub_zero, add_zero]⟩
  add_mem' := by
    rintro f f' ⟨c, hc, hf⟩ ⟨c', hc', hf'⟩
    refine ⟨fun g ↦ c g + c' g, hc.add hc', fun g h ↦ ?_⟩
    show f (g, h) + f' (g, h) = ρ g (c h + c' h) - (c (g * h) + c' (g * h)) + (c g + c' g)
    rw [hf, hf', map_add]
    abel
  smul_mem' := by
    rintro a f ⟨c, hc, hf⟩
    refine ⟨fun g ↦ a • c g, hc.const_smul a, fun g h ↦ ?_⟩
    show a • f (g, h) = ρ g (a • c h) - a • c (g * h) + a • c g
    rw [hf, map_smul, _root_.smul_add, smul_sub]

/-- `H²(G, M)`: continuous 2-cocycles modulo coboundaries. -/
@[instance_reducible]
def H2 : Type _ := Z2 ρ ⧸ (B2 ρ).comap (Z2 ρ).subtype
  deriving AddCommGroup, Module R

variable {ρ}

/-! ### Maps induced by a compatible pair -/

/-- `f ↦ u ∘ f ∘ φ` on continuous 1-cocycles. -/
abbrev pairMapZ1 : Z1 ρ →+ Z1 ρ' where
  toFun f := ⟨fun g ↦ u (f.1 (φ g)),
    (continuous_of_discreteTopology (f := u)).comp (f.2.1.comp (map_continuous φ)),
    fun g g' ↦ by
      show u (f.1 (φ (g * g'))) = u (f.1 (φ g)) + ρ' g (u (f.1 (φ g')))
      rw [map_mul, f.2.2, map_add, h]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero u)
  map_add' f f' := Subtype.ext (funext fun g ↦ map_add u (f.1 (φ g)) (f'.1 (φ g)))

/-- The map `H²(G, M) → H²(H, N)` given on cocycles by `f ↦ u ∘ f ∘ (φ × φ)`. -/
def pairMapH2 : H2 ρ →ₗ[R] H2 ρ' :=
  mapQ (comap (Z2 ρ).subtype (B2 ρ)) (comap (Z2 ρ').subtype (B2 ρ'))
    { toFun f :=
        ⟨fun p ↦ u (f.1 (p.map φ φ)),
          (continuous_of_discreteTopology (f := u)).comp
            (f.2.1.comp ((map_continuous φ).prodMap (map_continuous φ))),
          fun g g' g'' ↦ by
            show u (f.1 (φ (g * g'), φ g'')) = u (f.1 (φ g, φ (g' * g''))) -
              u (f.1 (φ g, φ g')) + ρ' g (u (f.1 (φ g', φ g'')))
            rw [map_mul, map_mul, f.2.2, map_add, map_sub, h]⟩
      map_add' f f' := Subtype.ext (funext fun p ↦ map_add u _ _)
      map_smul' a f := Subtype.ext (funext fun p ↦ map_smul u a _) }
    (by
      rintro f ⟨c, hc, hf⟩
      refine ⟨fun g ↦ u (c (φ g)),
        (continuous_of_discreteTopology (f := u)).comp (hc.comp (map_continuous φ)),
        fun g g' ↦ ?_⟩
      show u (f.1 (φ g, φ g')) =
        ρ' g (u (c (φ g'))) - u (c (φ (g * g'))) + u (c (φ g))
      have h_val : f.1 (φ g, φ g') = ρ (φ g) (c (φ g')) - c (φ g * φ g') + c (φ g) :=
        hf (φ g) (φ g')
      rw [h_val, map_add, map_sub, h, ← map_mul])

/-! ### Representations given by a homomorphism -/

variable (R) in
/-- The representation of `G` on `M` through a homomorphism `χ` into a monoid acting on `M`. -/
abbrev actionRep (M : Type*) [AddCommMonoid M] [Module R M] {G S : Type*} [Monoid G] [Monoid S]
    [DistribMulAction S M] [SMulCommClass S R M] (χ : G →* S) : Representation R G M :=
  (toModuleEnd R M).comp χ

/-- `g` acts on `M` as the scalar `χ g`. -/
def charRep (M : Type*) [AddCommGroup M] [Module R M] (χ : G →* Rˣ) : Representation R G M :=
  actionRep R M ((Units.coeHom R).comp χ)

end New

/-!
## `ℚ/ℤ` as `[0, 1)` and the carry cocycle
-/

section CyclicClass

open Int QuotientAddGroup

namespace New

/-- The group `ℚ/ℤ`, with the discrete topology. -/
def QZ : Type := AddCircle (1 : ℚ)
  deriving AddCommGroup, DivisibleBy _ ℤ

instance : TopologicalSpace QZ := ⊥

instance : DiscreteTopology QZ := ⟨rfl⟩

/-- Reduction modulo `1`. -/
def QZ.mk : ℚ →+ QZ := mk' (AddSubgroup.zmultiples 1)

/-- The representative in `[0, 1)`. -/
def QZ.fracRep (a : QZ) : ℚ := (a.equivIco 1 0 : ℚ)

/-- The digit carried when the representatives of `a` and `b` are added. -/
def QZ.carry (a b : QZ) : ℤ := if 1 ≤ fracRep a + fracRep b then 1 else 0

@[simp]
lemma QZ.mk_fracRep (a : QZ) : mk a.fracRep = a := a.coe_equivIco

/-- The representative of the class of `r` is its fractional part. -/
lemma QZ.fracRep_mk (r : ℚ) : fracRep (mk r) = fract r := by
  have h := AddCircle.coe_equivIco_mk_apply (1 : ℚ) r
  rw [div_one, mul_one] at h
  exact h

lemma QZ.fracRep_add (a b : QZ) : fracRep (a + b) = fract (fracRep a + fracRep b) := by
  conv_lhs => rw [← mk_fracRep a, ← mk_fracRep b, ← map_add, fracRep_mk]

private lemma QZ.fracRep_mem (a : QZ) : 0 ≤ fracRep a ∧ fracRep a < 1 := by
  rw [← mk_fracRep a, fracRep_mk]
  exact ⟨fract_nonneg _, fract_lt_one _⟩

/-- `carry a b = fracRep a + fracRep b - fracRep (a + b)`. -/
@[push_cast]
lemma QZ.cast_carry (a b : QZ) : carry a b = fracRep a + fracRep b - fracRep (a + b) := by
  obtain ⟨ha, ha'⟩ := fracRep_mem a
  obtain ⟨hb, hb'⟩ := fracRep_mem b
  rw [fracRep_add, carry]
  split_ifs with h
  · have h_red : fract (fracRep a + fracRep b) = fracRep a + fracRep b - 1 :=
      fract_eq_iff.mpr ⟨by linarith, by linarith, 1, by push_cast; ring⟩
    rw [h_red]
    push_cast
    ring
  · rw [fract_eq_self.mpr ⟨add_nonneg ha hb, not_le.mp h⟩]
    push_cast
    ring

/-- The carry is the integer part of the sum of the representatives. -/
lemma QZ.carry_eq_floor (a b : QZ) : carry a b = ⌊fracRep a + fracRep b⌋ := by
  have h : ((carry a b : ℤ) : ℚ) = (⌊fracRep a + fracRep b⌋ : ℤ) := by
    rw [cast_carry, fracRep_add, self_sub_fract]
  exact_mod_cast h

/-- Associativity of addition with carrying: the carry is a 2-cocycle. -/
lemma QZ.carry_add_add_carry (a b c : QZ) :
    carry (a + b) c + carry a b = carry a (b + c) + carry b c := by
  have h : ((carry (a + b) c : ℚ) + carry a b) = carry a (b + c) + carry b c := by
    rw [cast_carry, cast_carry, cast_carry, cast_carry, add_assoc a b c]
    ring
  exact_mod_cast h

/-- The failure of the carry to be additive is a coboundary: both sides compare the carries of
`(x + x') + (y + y')` and `(x + y) + (x' + y')`. -/
private lemma QZ.carry_add_add (x y x' y' : QZ) :
    carry (x + x') (y + y') - (carry x y + carry x' y') =
      carry (x + y) (x' + y') - carry y y' - carry x x' := by
  have h : (carry (x + x') (y + y') : ℚ) - (carry x y + carry x' y') =
      carry (x + y) (x' + y') - carry y y' - carry x x' := by
    simp only [cast_carry, add_add_add_comm x x' y y']
    ring
  exact_mod_cast h

variable {R G M : Type*} [CommRing R] [Group G] [TopologicalSpace G] [AddCommGroup M] [Module R M]
  [TopologicalSpace M] [DiscreteTopology M] (ρ : Representation R G M)

variable (G) in
/-- Continuous characters `G → ℚ/ℤ`. -/
abbrev QZChar : Submodule ℤ (G → QZ) := Z1 (Representation.trivial ℤ G QZ)

lemma QZChar.apply_mul (χ : QZChar G) (g h : G) :
    (χ : G → QZ) (g * h) = (χ : G → QZ) g + (χ : G → QZ) h :=
  χ.2.2 g h

/-- `(g, h) ↦ carry (χ g) (χ h) • w` is a continuous 2-cocycle for an invariant `w`. -/
lemma carry_smul_mem_Z2 (χ : QZChar G) (w : ρ.invariants) :
    (fun p : G × G ↦ ((χ : G → QZ) p.fst).carry ((χ : G → QZ) p.snd) • (w : M)) ∈ Z2 ρ := by
  refine ⟨(continuous_of_discreteTopology (f := fun q : QZ × QZ ↦ q.1.carry q.2 • (w : M))).comp
    ((χ.2.1.comp continuous_fst).prodMk (χ.2.1.comp continuous_snd)), fun g h k ↦ ?_⟩
  set f : G → QZ := (χ : G → QZ) with hf
  show (f (g * h)).carry (f k) • (w : M) =
    (f g).carry (f (h * k)) • (w : M) - (f g).carry (f h) • (w : M) +
      ρ g ((f h).carry (f k) • (w : M))
  have h_mul (a b : G) : f (a * b) = f a + f b := QZChar.apply_mul χ a b
  have h_inv : ρ g (w : M) = w := w.2 g
  rw [h_mul, h_mul, map_zsmul, h_inv, ← sub_smul, ← add_smul]
  congr 1
  have := QZ.carry_add_add_carry (f g) (f h) (f k)
  omega

/-- The class of `(g, h) ↦ carry (χ g) (χ h) • w`, additive in `χ` and in `w`. -/
def cyclicClass : QZChar G →+ ρ.invariants →+ H2 ρ :=
  AddMonoidHom.mk'
    (fun χ ↦
      AddMonoidHom.mk'
        (fun w ↦ Submodule.Quotient.mk
          ⟨fun p ↦ (χ.1 p.1).carry (χ.1 p.2) • (w : M), carry_smul_mem_Z2 ρ χ w⟩)
        (fun w w' ↦ congrArg Submodule.Quotient.mk
          (Subtype.ext (funext fun p ↦ _root_.smul_add _ (w : M) (w' : M)))))
    (fun χ ψ ↦ by
      refine AddMonoidHom.ext fun w ↦ (Submodule.Quotient.eq _).mpr ?_
      have hc : Continuous fun q : QZ × QZ ↦ -(q.1.carry q.2 • (w : M)) :=
        continuous_of_discreteTopology
      have hχψ : Continuous fun g : G ↦ (χ.1 g, ψ.1 g) := χ.2.1.prodMk ψ.2.1
      have hcont : Continuous fun g : G ↦ -((χ.1 g).carry (ψ.1 g) • (w : M)) := by
        simpa only [Function.comp_def] using hc.comp hχψ
      refine ⟨fun g ↦ -((χ.1 g).carry (ψ.1 g) • (w : M)), hcont, fun g h ↦ ?_⟩
      have h_inv : ρ g (w : M) = w := w.2 g
      show (χ.1 g + ψ.1 g).carry (χ.1 h + ψ.1 h) • (w : M) -
          ((χ.1 g).carry (χ.1 h) • (w : M) + (ψ.1 g).carry (ψ.1 h) • (w : M)) =
        ρ g (-((χ.1 h).carry (ψ.1 h) • (w : M))) -
          -((χ.1 (g * h)).carry (ψ.1 (g * h)) • (w : M)) + -((χ.1 g).carry (ψ.1 g) • (w : M))
      rw [QZChar.apply_mul χ, QZChar.apply_mul ψ, map_neg, map_zsmul, h_inv, ← add_smul,
        ← sub_smul, QZ.carry_add_add, sub_smul, sub_smul]
      abel)

end New

end CyclicClass

/-!
## Definitions for local class field theory

Objects fixed by a characteristic property are chosen by `epsilon`.
-/

section LocalDefs

open NumberField Units
open scoped Classical

namespace New

variable {Γ K Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω]
  (A : ValuationSubring Ω) [TopologicalSpace Γ]

/-- `π` is a uniformiser of `K` for `A`: `x` is divisible by the prime iff it is at least as
divisible as `π`. -/
def IsUniformiser (π : K) : Prop :=
  ∀ x : K, valuationVia K A x < 1 ↔ valuationVia K A x ≤ valuationVia K A π

/-- The numbers fixed by the subgroup `H`. -/
abbrev fixedFieldOf [IsProGalois Γ K Ω] (H : Subgroup Γ) : IntermediateField K Ω :=
  FixedPoints.intermediateField H

variable (Ω) (χ : QZChar Γ)

/-- The cyclotomic character modulo `N`: `g ζ = ζ ^ a` with `a ∈ (ZMod N)ˣ`. -/
def cyclotomicCharMod (N : ℕ) [NeZero N] [HasEnoughRootsOfUnity Ω N] : Γ →* (ZMod N)ˣ :=
  (modularCyclotomicCharacter Ω (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N)).comp
    (MulSemiringAction.toRingAut Γ Ω)

/-! ### Characters as homomorphisms -/

/-- A character `χ : Γ → ℚ/ℤ` as a homomorphism to `ℚ/ℤ` written multiplicatively. -/
def QZChar.toHom : Γ →* Multiplicative QZ :=
  MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd ((χ : Γ → QZ) g))
    (fun g h ↦ congrArg Multiplicative.ofAdd (QZChar.apply_mul χ g h))

/-- The kernel of a character. -/
abbrev QZChar.ker : Subgroup Γ := (toHom χ).ker

lemma QZChar.toHom_apply (g : Γ) : toHom χ g = Multiplicative.ofAdd ((χ : Γ → QZ) g) := rfl

lemma QZChar.mem_ker_iff {g : Γ} : g ∈ QZChar.ker χ ↔ (χ : Γ → QZ) g = 0 :=
  MonoidHom.mem_ker.trans ofAdd_eq_one

lemma QZChar.isClosed_ker : IsClosed (QZChar.ker χ : Set Γ) := by
  refine isOpen_compl_iff.mp ?_
  have h_eq : (QZChar.ker χ : Set Γ)ᶜ = (χ : Γ → QZ) ⁻¹' {0}ᶜ := by
    ext g
    exact not_congr (QZChar.mem_ker_iff χ)
  rw [h_eq]
  exact (isOpen_discrete _).preimage χ.2.1

/-- The character induced on the topological abelianisation. -/
def QZChar.abelianLift [IsTopologicalGroup Γ] (χ : QZChar Γ) :
    TopologicalAbelianization Γ →* Multiplicative QZ :=
  QuotientGroup.lift (commutator Γ).topologicalClosure (toHom χ)
    (Subgroup.topologicalClosure_minimal _
      (Abelianization.commutator_subset_ker (toHom χ)) (QZChar.isClosed_ker χ))

variable (Γ)

/-- A non-zero element of `K`, seen as a `Γ`-invariant element of `Ωˣ`. -/
def DiscreteUnits.ofBase [SMulCommClass Γ K Ω] :
    Additive Kˣ →+ (unitsRep (Γ := Γ) (Ω := Ω)).invariants :=
  (map (algebraMap K Ω)).toAdditive.codRestrict unitsRep.invariants
    fun x g ↦ Units.ext (smul_algebraMap g (x.toMul : K))

end New

namespace New

variable (Γ K : Type*) {Ω : Type*} [Group Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] (A : ValuationSubring Ω) [TopologicalSpace Γ]

section

variable [IsTopologicalGroup Γ]

/-! ### The order, the class of an invariant and the local Artin map -/

/-- The size of the residue field of `A ∩ K` (zero if infinite). -/
abbrev residueCard : ℕ := Nat.card (IsLocalRing.ResidueField (valRingBelow K A))

/-- The order normalised on `K`: an additive `f : Ωˣ → ℚ` with `n * f x = a` exactly when `x ^ n`
and `π ^ a` are equally divisible. Unspecified if there is none. -/
def ordRat : DiscreteUnits Ω →+ ℚ :=
  Classical.epsilon fun f : DiscreteUnits Ω →+ ℚ ↦
    ∀ π : Kˣ, IsUniformiser A (π : K) → ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
      A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a

/-- `ordRat` has its defining property as soon as some additive map has it. -/
lemma valuation_pow_eq_iff_mul_ordRat_eq_of_exists
    (h_exists : ∃ f : DiscreteUnits Ω →+ ℚ, ∀ π : Kˣ, IsUniformiser A (π : K) →
      ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
        A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * f x = a)
    (π : Kˣ) (hπ : IsUniformiser A (π : K)) (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ) :
    A.valuation x.toMul ^ n = valuationVia K A π ^ a ↔ n * ordRat K A x = a :=
  Classical.epsilon_spec h_exists π hπ x n a

/-- `b : ℚ/ℤ → H²(Γ, Ωˣ)` sends `r` to the class of invariant `r`: it is injective, and for an
unramified character `χ`, a Frobenius `φ` and an invariant `w` of order `n`,
`cyclicClass χ w = n • b (χ φ)`. -/
def IsClassOfInvariant (b : QZ →+ H2 (unitsRep (Γ := Γ) (Ω := Ω))) : Prop :=
  Function.Injective b ∧
  ∀ χ : QZChar Γ,
    (∀ g ∈ inertiaGroup Γ A, (χ : Γ → QZ) g = 0) →
    ∀ φ : Γ, IsFrob A (residueCard K A) φ →
    ∀ (w : (unitsRep (Γ := Γ) (Ω := Ω)).invariants) (n : ℤ),
      ordRat K A (w : DiscreteUnits Ω) = n →
      cyclicClass unitsRep χ w = n • b ((χ : Γ → QZ) φ)

/-- A chosen map with the property `IsClassOfInvariant`. -/
def Cohomology.classOfInvariant : QZ →+ H2 (unitsRep (Γ := Γ) (Ω := Ω)) :=
  Classical.epsilon (IsClassOfInvariant Γ K A)

omit [IsTopologicalGroup Γ] in
lemma Cohomology.isClassOfInvariant_classOfInvariant_of_exists
    (h_exists : ∃ b : QZ →+ H2 (unitsRep (Γ := Γ) (Ω := Ω)), IsClassOfInvariant Γ K A b) :
    IsClassOfInvariant Γ K A (Cohomology.classOfInvariant Γ K A) :=
  Classical.epsilon_spec h_exists

/-- `f : Lˣ → Γ^ab` is the local Artin map:
`classOfInvariant (χ (f x)) = -cyclicClass χ x` for all characters `χ`. -/
def IsLocalArtin {L : Type*} [Field L] [Algebra L Ω] [SMulCommClass Γ L Ω]
    (f : Lˣ →* TopologicalAbelianization Γ) : Prop :=
  ∀ (χ : QZChar Γ) (x : Lˣ),
    Cohomology.classOfInvariant Γ K A (QZChar.abelianLift χ (f x)).toAdd =
      -cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))

end

variable {K} [IsProGalois Γ K Ω] [NumberField K] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

/-! ### The local Artin map at a prime of a number field -/

/-- The local Artin map at `v`, from `K_vˣ` to the abelianised decomposition group. -/
def localArtin : (v.adicCompletion K)ˣ →* TopologicalAbelianization (decompGroup Γ A) :=
  Classical.epsilon fun f : (v.adicCompletion K)ˣ →* TopologicalAbelianization (decompGroup Γ A) ↦
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      (f.comp (map (algebraMap K (v.adicCompletion K)).toMonoidHom))

lemma isLocalArtin_localArtin_comp_of_exists
    (h_exists : ∃ f : (v.adicCompletion K)ˣ →* TopologicalAbelianization (decompGroup Γ A),
      IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
        (f.comp (map (algebraMap K (v.adicCompletion K)).toMonoidHom))) :
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      ((localArtin Γ A v).comp (map (algebraMap K (v.adicCompletion K)).toMonoidHom)) :=
  Classical.epsilon_spec h_exists

/-- A chosen place of the algebraic numbers over `v`. -/
def placeOver [Algebra K New.Ω] : ClosurePlace := Classical.epsilon fun A ↦ IsPlaceOver A v

omit [NumberField K] in
lemma isPlaceOver_placeOver_of_exists [Algebra K New.Ω]
    (h_exists : ∃ B : ClosurePlace, IsPlaceOver B v) :
    IsPlaceOver (placeOver v) v :=
  Classical.epsilon_spec h_exists

end New

end LocalDefs

/-!
## Discrete modules: restriction, exact sequences, functions on a finite quotient
-/

section DiscreteModule

variable (R Γ : Type)
  {G : Type*} [CommRing R] [Group Γ] [TopologicalSpace Γ] [Group G] [TopologicalSpace G]

/-- A discrete `Γ`-module over `R`: a module with the discrete topology and a continuous linear
action. -/
structure New.DiscreteModule where of ::
  /-- The underlying type. -/
  {V : Type}
  /-- `V` is an abelian group. -/
  [addCommGroup : AddCommGroup V]
  /-- `V` is an `R`-module. -/
  [moduleR : Module R V]
  /-- The topology on `V`. -/
  [topologicalSpace : TopologicalSpace V]
  /-- The topology on `V` is discrete. -/
  [discrete : DiscreteTopology V]
  /-- The `R`-linear action of `Γ` on `V`. -/
  ρ : Representation R Γ V
  /-- The action map `Γ × V → V` is continuous. -/
  continuous : Continuous (ρ · ·).uncurry := by
    simp [continuous_prod_of_discrete_right, LinearMap.pi, LinearMap.restrict_apply]
    fun_prop

/-- The inclusion of a subgroup. -/
def New.subgroupIncl (U : Subgroup G) : U →ₜ* G := ContinuousMonoidHom.mk U.subtype

end DiscreteModule

namespace New.DiscreteModule

attribute [instance] addCommGroup moduleR topologicalSpace discrete

attribute [fun_prop] continuous

variable {R Γ : Type} {G : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [Group G]
  [TopologicalSpace G] (M A : DiscreteModule R Γ)

instance : CoeSort (DiscreteModule R Γ) Type := ⟨V⟩

/-! ### Morphisms, cohomology and restriction -/

/-- Equivariant linear maps. -/
abbrev Hom : Type := M.ρ.IntertwiningMap A.ρ

variable {M} {N P : DiscreteModule R Γ} (ι : M.Hom N) (π : N.Hom P) (φ : G →ₜ* Γ)

/-- `m ↦ (g ↦ g m - m)` as a map into continuous 1-cocycles. -/
abbrev coboundary : A.V →ₗ[R] Z1 A.ρ :=
  (coboundaryMap A.ρ).codRestrict (Z1 A.ρ) fun m ↦ by
    refine ⟨?_, fun g h ↦ ?_⟩
    · have h_act : Continuous fun g : Γ ↦ A.ρ g m :=
        A.continuous.comp (continuous_id.prodMk continuous_const)
      exact (continuous_of_discreteTopology (f := fun x : A.V ↦ x - m)).comp h_act
    · show A.ρ (g * h) m - m = (A.ρ g m - m) + A.ρ g (A.ρ h m - m)
      rw [map_mul, Module.End.mul_apply, map_sub]
      abel

/-- The invariants. -/
abbrev H0 : Submodule R A.V := A.ρ.invariants

/-- `H²(Γ, A)`. -/
abbrev H2 : Type := New.H2 A.ρ

/-- `A` viewed as a `G`-module through `φ`. -/
abbrev restrictAlong : DiscreteModule R G :=
  of (A.ρ.comp φ.toMonoidHom) (A.continuous.comp ((map_continuous φ).prodMap continuous_id))

/-- `A` viewed as a module over a subgroup. -/
abbrev restrictTo (U : Subgroup Γ) : DiscreteModule R U := A.restrictAlong (subgroupIncl U)

/-- Restriction `H²(Γ, A) → H²(U, A)`: restrict the function of two variables. -/
abbrev resH2 (U : Subgroup Γ) : A.H2 →ₗ[R] (A.restrictTo U).H2 :=
  pairMapH2 (subgroupIncl U) LinearMap.id (fun _ _ ↦ rfl)

/-- The map on `H²` given by composing cocycles with an equivariant map. -/
abbrev Hom.mapH2 : New.H2 M.ρ →ₗ[R] New.H2 N.ρ :=
  pairMapH2 (ContinuousMonoidHom.id Γ) ι.toLinearMap ι.isIntertwining

/-! ### Short exact sequences -/

/-- `0 → M → N → P → 0` is exact. -/
def IsShortExact : Prop := (⇑ι).Injective ∧ (⇑ι).Exact π ∧ (⇑π).Surjective

variable {ι π} (W : Submodule R A.V) (h : ∀ (g : Γ), W ≤ Submodule.comap (A.ρ g) W)

/-- Exactness is a statement about the underlying maps, so restriction keeps it. -/
lemma IsShortExact.restrictAlong (h_exact : IsShortExact ι π) :
    (M.restrictAlong φ).IsShortExact (N := N.restrictAlong φ) (P := P.restrictAlong φ)
      ⟨ι.toLinearMap, fun g : G ↦ ι.isIntertwining' (φ g)⟩
      ⟨π.toLinearMap, fun g : G ↦ π.isIntertwining' (φ g)⟩ :=
  ⟨h_exact.1, h_exact.2.1, h_exact.2.2⟩

/-- A stable submodule as a discrete module. -/
abbrev submodule : DiscreteModule R Γ := of (A.ρ.subrepresentation W h)

private lemma discreteTopology_quotient : DiscreteTopology (A.V ⧸ W) :=
  discreteTopology_iff_forall_isOpen.mpr fun _ ↦ isOpen_coinduced.mpr (isOpen_discrete _)

/-- The quotient by a stable submodule. -/
abbrev quotient : DiscreteModule R Γ :=
  of (A.ρ.quotient W h) (by
    have := discreteTopology_quotient A W
    refine continuous_prod_of_discrete_right.mpr fun q ↦ ?_
    obtain ⟨m, rfl⟩ := W.mkQ_surjective q
    have h_act : Continuous fun g : Γ ↦ A.ρ g m :=
      A.continuous.comp (continuous_id.prodMk continuous_const)
    exact (continuous_of_discreteTopology (f := W.mkQ)).comp h_act)
    (discrete := discreteTopology_quotient A W)

lemma isShortExact_submodule (W : Submodule R A.V)
    (hW_stable : ∀ g : Γ, W ≤ Submodule.comap (A.ρ g) W) :
    (A.submodule W hW_stable).IsShortExact (P := A.quotient W hW_stable)
      ⟨W.subtype, fun _ : Γ ↦ rfl⟩ ⟨W.mkQ, fun _ : Γ ↦ rfl⟩ :=
  ⟨W.injective_subtype, LinearMap.exact_subtype_mkQ W, W.mkQ_surjective⟩

end New.DiscreteModule

namespace New.DiscreteModule

/-! ### Functions on a finite quotient `Γ ⧸ U` -/

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] (A : DiscreteModule R Γ)
  [IsTopologicalGroup Γ] (U : Subgroup Γ) [Finite (Γ ⧸ U)] [DiscreteTopology (Γ ⧸ U)]

/-- Vectors indexed by `Γ ⧸ U` with entries in `A`, with `(g f) x = g (f (g⁻¹ x))`. -/
abbrev funModule : DiscreteModule R Γ :=
  of
    { toFun g := LinearMap.pi fun x : Γ ⧸ U ↦ A.ρ g ∘ₗ LinearMap.proj (g⁻¹ • x)
      map_one' := by
        refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
        show A.ρ 1 (f ((1 : Γ)⁻¹ • x)) = f x
        rw [inv_one, one_smul, map_one]
        rfl
      map_mul' g g' := by
        refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
        show A.ρ (g * g') (f ((g * g')⁻¹ • x)) = A.ρ g (A.ρ g' (f (g'⁻¹ • g⁻¹ • x)))
        rw [mul_inv_rev, mul_smul, map_mul]
        rfl }

/-- Constant vectors. -/
def const : A.Hom (A.funModule U) := ⟨LinearMap.const, fun _ : Γ ↦ rfl⟩

attribute [local instance low] Fintype.ofFinite in
/-- The sum of the entries; `g` only permutes the indices. -/
def sum : (A.funModule U).Hom A :=
  ⟨∑ x : Γ ⧸ U, LinearMap.proj x, fun g : Γ ↦ by
    refine LinearMap.ext fun f : Γ ⧸ U → A.V ↦ ?_
    show (∑ x : Γ ⧸ U, LinearMap.proj (R := R) (φ := fun _ ↦ A.V) x)
        (fun x ↦ A.ρ g (f (g⁻¹ • x))) =
      A.ρ g ((∑ x : Γ ⧸ U, LinearMap.proj (R := R) (φ := fun _ ↦ A.V) x) f)
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply]
    rw [map_sum]
    exact Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun x : Γ ⧸ U ↦ A.ρ g (f x))⟩

end New.DiscreteModule

/-!
## Counting continuous 1-cocycles along exact sequences

`Nat.card` is `0` on infinite types.
-/

section CocycleCounts

open Function Set AddSubgroup

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  {M N P : DiscreteModule R Γ} (ι : M.Hom N) {π : N.Hom P}

/-- Composing 1-cocycles with an equivariant map. -/
abbrev Hom.mapZ1 : New.Z1 M.ρ →+ New.Z1 N.ρ :=
  pairMapZ1 (ContinuousMonoidHom.id Γ) ι.toLinearMap ι.isIntertwining

/-- Every fibre of `g` on `W` is a translate of `f⁻¹ W`, so `|W| = |f⁻¹ W| · |g W|`. -/
lemma card_eq_mul_of_exact {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C] (f : A →+ B)
    (g : B →+ C) (hf : Injective f) (h_exact : Exact f g) (W : AddSubgroup B) :
    Nat.card W = Nat.card (comap f W) * Nat.card (map g W) := by
  let ψ : W →+ map g W := g.addSubgroupMap W
  have h_ker : Nat.card (comap f W) = Nat.card ψ.ker := by
    refine Nat.card_congr (Equiv.ofBijective (fun a ↦ ⟨⟨f a.1, a.2⟩,
      AddMonoidHom.mem_ker.mpr (Subtype.ext (h_exact.apply_apply_eq_zero a.1))⟩) ⟨?_, ?_⟩)
    · intro a b h
      exact Subtype.ext (hf (congrArg (fun z : ψ.ker ↦ (z.1 : B)) h))
    · rintro ⟨⟨b, hb⟩, hk⟩
      obtain ⟨a, ha⟩ := (h_exact b).mp (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hk))
      exact ⟨⟨a, show f a ∈ W by rwa [ha]⟩, Subtype.ext (Subtype.ext ha)⟩
  have h_range : ψ.range = ⊤ := AddMonoidHom.range_eq_top.mpr (g.addSubgroupMap_surjective W)
  rw [h_ker, ← card_mul_index ψ.ker, index_ker, h_range, card_top]

/-- `|N| = |M| · |P|` in a short exact sequence. -/
lemma IsShortExact.card_eq_card_mul_card {ι : M.Hom N} (h : M.IsShortExact ι π) :
    Nat.card N = Nat.card M * Nat.card P := by
  obtain ⟨h_inj, h_exact, h_surj⟩ : Injective ι ∧ Exact ι π ∧ Surjective π := h
  let ψ : N.V →+ P.V := π.toLinearMap.toAddMonoidHom
  have h_ker : Nat.card M = Nat.card ψ.ker := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun m ↦ ⟨ι m, AddMonoidHom.mem_ker.mpr (h_exact.apply_apply_eq_zero m)⟩) ⟨?_, ?_⟩)
    · exact fun a b h ↦ h_inj (congrArg Subtype.val h)
    · rintro ⟨n, hn⟩
      obtain ⟨m, hm⟩ := (h_exact n).mp (AddMonoidHom.mem_ker.mp hn)
      exact ⟨m, Subtype.ext hm⟩
  have h_range : ψ.range = ⊤ := AddMonoidHom.range_eq_top.mpr h_surj
  rw [h_ker, ← card_mul_index ψ.ker, index_ker, h_range, card_top]

/-- A function with values in `M` is a continuous cocycle if its image in `N` is one: `M → N` has
a left inverse, continuous as `N` is discrete. -/
private lemma mem_Z1_of_injective_of_comp_mem_Z1 (hι : Injective ι) (f : Γ → M)
    (hf : ⇑ι ∘ f ∈ New.Z1 N.ρ) : f ∈ New.Z1 M.ρ := by
  refine ⟨?_, fun g g' ↦ hι ?_⟩
  · have h_eq : f = Function.invFun ι ∘ (⇑ι ∘ f) :=
      funext fun x ↦ (Function.leftInverse_invFun hι (f x)).symm
    rw [h_eq]
    exact (continuous_of_discreteTopology (f := Function.invFun ι)).comp hf.1
  · rw [map_add, ι.isIntertwining]
    exact hf.2 g g'

/-- The count for a group `W` of continuous 1-cocycles along `0 → M → N → P`. -/
lemma Hom.card_eq_card_comap_mul_card_map (hι : Injective ι) (h_exact : Exact ι π)
    (W : AddSubgroup (New.Z1 N.ρ)) :
    Nat.card W = Nat.card (comap ι.mapZ1 W) * Nat.card (map π.mapZ1 W) := by
  refine card_eq_mul_of_exact ι.mapZ1 π.mapZ1
    (fun a b h ↦ Subtype.ext (funext fun x ↦ hι (congrFun (congrArg Subtype.val h) x)))
    (fun c ↦ ⟨fun h_zero ↦ ?_, ?_⟩) W
  · have h_range (x : Γ) : ∃ m : M, ι m = (c : Γ → N) x :=
      (h_exact _).mp (congrFun (congrArg Subtype.val h_zero) x)
    have h_comp : ⇑ι ∘ (fun x ↦ Function.invFun ι ((c : Γ → N) x)) = (c : Γ → N) :=
      funext fun x ↦ Function.invFun_eq (h_range x)
    exact ⟨⟨fun x ↦ Function.invFun ι ((c : Γ → N) x),
      mem_Z1_of_injective_of_comp_mem_Z1 ι hι _ (by rw [h_comp]; exact c.2)⟩, Subtype.ext h_comp⟩
  · rintro ⟨a, rfl⟩
    exact Subtype.ext (funext fun x ↦ h_exact.apply_apply_eq_zero ((a : Γ → M) x))

end New.DiscreteModule

end CocycleCounts

end
