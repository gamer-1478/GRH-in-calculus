import Lib.Adelic.Hecke.ClassSums
import Lib.ClassField.GaloisCohomology.ShapiroCorestriction
import Lib.ClassField.Places.LocalFields

/-!
# Cup products, Hilbert 90, Kummer cocycles and cyclic symbols

`Ωˣ` is written additively (`New.DiscreteUnits`, action `New.unitsRep`). Classes in `H²` are
explicit functions of two variables, and every identity in `H²` is proved by writing down a
1-cochain.

* The cup product of 1-cocycles is `(g, h) ↦ b (x g) (g (y h))`; the sign rule has the primitive
  `g ↦ -b (x g) (y g)`.
* Descent and Hilbert 90 are traces over a finite set of cosets; linear independence of characters
  shows that some trace is non-zero.
* For a character `χ : Γ → ℚ/ℤ` with kernel `U`, a 2-cocycle that vanishes on `U` is modified in
  three steps until it depends on cosets only, and then equals `-carry(χ g, χ h) • s` up to a
  coboundary, where `s` is the sum of its values against a generator of `Γ ⧸ U`.
* `(χ, w) = 0` makes `w` a norm: summing the defining relation over the cosets gives the element
  whose norm is `w`.

Sources: J.-P. Serre, *Local Fields*, VIII.4 and X; Neukirch–Schmidt–Wingberg, *Cohomology of
Number Fields*, Ch. I and VI.
-/

noncomputable section

/-! ## The multiplicative group written additively -/

namespace New.DiscreteUnits

variable {Ω Γ K : Type*} [Field Ω] (x : DiscreteUnits Ω)
  (a : Ω) [Group Γ] [Field K] [Algebra K Ω] [MulSemiringAction Γ Ω] [SMulCommClass Γ K Ω]

@[ext]
lemma ext {x y : DiscreteUnits Ω} (h : x.toMul.val = y.toMul.val) : x = y :=
  Additive.toMul.injective (Units.ext h)

/-- A non-zero element of `Ω` as an element of `New.DiscreteUnits Ω`. -/
def ofNeZero (ha : a ≠ 0) : DiscreteUnits Ω := Additive.ofMul (Units.mk0 a ha)

@[simp]
theorem val_ofNeZero (ha : a ≠ 0) : ((ofNeZero a ha).toMul : Ω) = a := rfl

@[simp]
lemma val_unitsRep (g : Γ) : (unitsRep g x).toMul.val = g • x.toMul.val := rfl

@[simp]
lemma val_ofBase (a : Additive Kˣ) :
    ((ofBase Γ Ω a : DiscreteUnits Ω).toMul : Ω) = algebraMap K Ω (a.toMul : K) :=
  rfl

/-- In an algebraically closed field every unit has an `n`-th root, `n ≠ 0`. -/
lemma exists_nsmul (x : DiscreteUnits Ω) [IsAlgClosed Ω] {n : ℕ} (hn : n ≠ 0) :
    ∃ y : DiscreteUnits Ω, n • y = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : Ω) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hz
    exact x.toMul.ne_zero hz.symm
  exact ⟨ofNeZero z hz0, ext hz⟩

end New.DiscreteUnits

/-! ## Annihilators, Hom modules and cup products -/

namespace New

open Function Topology DiscreteModule

variable {R R' S : Type}
  (Γ : Type) [CommRing R] [CommRing R'] [CommRing S] [Group Γ] [TopologicalSpace Γ]
  {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [MulSemiringAction Γ Ω] [IsAlgClosed Ω]
  [IsProGalois Γ K Ω] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- `Ωˣ`, written additively, as a discrete `Γ`-module. -/
abbrev unitsModule : DiscreteModule ℤ Γ :=
  of (unitsRep (Γ := Γ) (Ω := Ω)) <|
    continuous_prod_of_discrete_right.2 fun x ↦
      (IsLocallyConstant.iff_continuous _).mp <|
        (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ by
          filter_upwards [(isLocallyConstant_smul (x.toMul : Ω)).eventually_eq g] with g' hg'
          exact DiscreteUnits.ext hg'

/-- Additive maps from a finite group to `Ωˣ` take values in roots of unity of bounded order. -/
instance [Finite A] : Finite (A →+ DiscreteUnits Ω) := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  have h_mem (f : A →+ DiscreteUnits Ω) (a : A) :
      (f a).toMul ∈ rootsOfUnity (Nat.card A) Ω := by
    have h : Nat.card A • f a = 0 := by rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
    exact (mem_rootsOfUnity _ _).mpr (congrArg Additive.toMul h)
  refine Finite.of_injective
    (fun (f : A →+ DiscreteUnits Ω) (a : A) ↦
      (⟨(f a).toMul, h_mem f a⟩ : rootsOfUnity (Nat.card A) Ω)) fun f f' h ↦ ?_
  exact AddMonoidHom.ext fun a ↦ Additive.toMul.injective (congrArg Subtype.val (congrFun h a))

/-- `Ωˣ` is divisible: take an `|n|`-th root and adjust the sign. -/
instance : DivisibleBy (DiscreteUnits Ω) ℤ where
  div x n := if hn : n = 0 then 0 else
    n.sign • Classical.choose (DiscreteUnits.exists_nsmul x (Int.natAbs_ne_zero.mpr hn))
  div_zero _ := dif_pos rfl
  div_cancel {n} x hn := by
    rw [dif_neg hn, smul_smul, mul_comm, Int.sign_mul_self_eq_natAbs, natCast_zsmul]
    exact Classical.choose_spec (DiscreteUnits.exists_nsmul x (Int.natAbs_ne_zero.mpr hn))

variable {Γ}
  (W : DiscreteModule S Γ) (M : DiscreteModule R Γ) (N : DiscreteModule R' Γ) (b : A →+ B →+ C)

/-! ### Annihilators -/

/-- The elements of `B` orthogonal to the subgroup `L` of `A`. -/
def pairingAnnihilator (L : AddSubgroup A) : AddSubgroup B where
  carrier := {y : B | ∀ x ∈ L, b x y = 0}
  zero_mem' x _ := map_zero (b x)
  add_mem' hy hy' x hx := by rw [map_add, hy x hx, hy' x hx, add_zero]
  neg_mem' hy x hx := by rw [map_neg, hy x hx, neg_zero]

/-- The index of the right kernel divides the index of the left kernel: `B` modulo the former
embeds into the dual of `A` modulo the latter. -/
lemma index_ker_flip_dvd (e : QZ ≃+ C) (β : A →+ B →+ C) : β.flip.ker.index ∣ β.ker.index := by
  rcases finite_or_infinite (A ⧸ β.ker) with h_fin | h_inf
  swap
  · rw [show β.ker.index = 0 from AddSubgroup.index_eq_zero_iff_infinite.mpr h_inf]
    exact dvd_zero _
  have h_desc (y : B) : β.ker ≤ (e.symm.toAddMonoidHom.comp (β.flip y)).ker := by
    intro a ha
    show e.symm (β a y) = 0
    rw [show β a = 0 from ha, AddMonoidHom.zero_apply, map_zero]
  let F : B →+ (A ⧸ β.ker →+ QZ) := AddMonoidHom.mk'
    (fun y ↦ QuotientAddGroup.lift β.ker (e.symm.toAddMonoidHom.comp (β.flip y)) (h_desc y))
    fun y y' ↦ by
      refine DFunLike.ext _ _ fun q ↦ ?_
      induction q using QuotientAddGroup.induction_on with
      | H a =>
        show e.symm (β a (y + y')) = e.symm (β a y) + e.symm (β a y')
        rw [map_add, map_add]
  have h_ker : F.ker = β.flip.ker := by
    ext y
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    constructor
    · intro h
      refine AddMonoidHom.ext fun a ↦ ?_
      have h_at : e.symm (β a y) = 0 := DFunLike.congr_fun h (a : A ⧸ β.ker)
      exact (map_eq_zero_iff e.symm e.symm.injective).mp h_at
    · intro h
      refine DFunLike.ext _ _ fun q ↦ ?_
      induction q using QuotientAddGroup.induction_on with
      | H a =>
        show e.symm (β a y) = 0
        rw [show β a y = 0 from DFunLike.congr_fun h a, map_zero]
  rw [← h_ker, AddSubgroup.index_ker, show β.ker.index = Nat.card (A ⧸ β.ker) from rfl,
    ← card_hom_QZ (A ⧸ β.ker)]
  exact AddSubgroup.card_addSubgroup_dvd_card F.range

/-- `#L^⊥ · #L = #B · #(L ∩ left kernel)`. -/
lemma card_pairingAnnihilator_mul_card (b : A →+ B →+ C) (e : QZ ≃+ C) (L : AddSubgroup A) :
    Nat.card (pairingAnnihilator b L) * Nat.card L = Nat.card B * Nat.card ↥(b.ker ⊓ L) := by
  let β : L →+ B →+ C := b.comp L.subtype
  have h_index : β.flip.ker.index = β.ker.index :=
    dvd_antisymm (index_ker_flip_dvd e β) (index_ker_flip_dvd e β.flip)
  have h_ann : pairingAnnihilator b L = β.flip.ker :=
    AddSubgroup.ext fun y ↦ ⟨fun h ↦ AddMonoidHom.ext fun x ↦ h x x.2,
      fun h x hx ↦ DFunLike.congr_fun h ⟨x, hx⟩⟩
  have h_left : Nat.card β.ker = Nat.card ↥(b.ker ⊓ L) := by
    refine Nat.card_congr (Equiv.ofBijective (fun x ↦ ⟨x.1.1, x.2, x.1.2⟩)
      ⟨fun x y h ↦ ?_, fun a ↦ ⟨⟨⟨a.1, a.2.2⟩, a.2.1⟩, rfl⟩⟩)
    exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(b.ker ⊓ L) ↦ (z : A)) h))
  rw [h_ann, ← h_left, ← β.ker.card_mul_index, ← β.flip.ker.card_mul_index, h_index]
  ring

/-! ### Hom modules and cup products -/

/-- Additive maps between two groups carry the discrete topology. -/
instance : TopologicalSpace (A →+ B) := ⊥

instance : DiscreteTopology (A →+ B) := ⟨rfl⟩

/-- `Hom(M, Ωˣ)` for a finite `M`, with `(g f) m = g (f (g⁻¹ m))`. -/
abbrev DiscreteModule.cartierDual [Finite M] : DiscreteModule ℤ Γ :=
  let W : DiscreteModule ℤ Γ := unitsModule Γ
  of (V := M.V →+ W.V)
      { toFun g := AddMonoidHom.toIntLinearMap (AddMonoidHom.mk'
          (fun f : M.V →+ W.V ↦
            (W.ρ g).toAddMonoidHom.comp (f.comp (M.ρ g⁻¹).toAddMonoidHom))
          fun f f' ↦ AddMonoidHom.ext fun m ↦ map_add (W.ρ g) (f (M.ρ g⁻¹ m)) (f' (M.ρ g⁻¹ m)))
        map_one' := LinearMap.ext fun f ↦ AddMonoidHom.ext fun m ↦ by
          show W.ρ 1 (f (M.ρ 1⁻¹ m)) = f m
          rw [inv_one, map_one, map_one]
          rfl
        map_mul' g g' := LinearMap.ext fun f ↦ AddMonoidHom.ext fun m ↦ by
          show W.ρ (g * g') (f (M.ρ (g * g')⁻¹ m)) = W.ρ g (W.ρ g' (f (M.ρ g'⁻¹ (M.ρ g⁻¹ m))))
          rw [mul_inv_rev, map_mul, map_mul]
          rfl } <| by
    -- `g f` is determined by finitely many values, each locally constant in `g`.
    refine continuous_prod_of_discrete_right.2 fun f ↦ ?_
    refine (IsLocallyConstant.iff_continuous _).mp
      ((IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_)
    have h_at (m : M.V) :
        ∀ᶠ g' in 𝓝 g, W.ρ g' (f (M.ρ g'⁻¹ m)) = W.ρ g (f (M.ρ g⁻¹ m)) := by
      have hc₁ : Continuous fun g' : Γ ↦ M.ρ g'⁻¹ m :=
        M.continuous.comp (continuous_inv.prodMk continuous_const)
      have hc₂ : Continuous fun g' : Γ ↦ W.ρ g' (f (M.ρ g⁻¹ m)) :=
        W.continuous.comp (continuous_id.prodMk continuous_const)
      filter_upwards [((IsLocallyConstant.iff_continuous _).mpr hc₁).eventually_eq g,
        ((IsLocallyConstant.iff_continuous _).mpr hc₂).eventually_eq g] with g' e₁ e₂
      rw [e₁, e₂]
    filter_upwards [Filter.eventually_all.2 h_at] with g' hg'
    exact AddMonoidHom.ext hg'

variable (b : M.V →+ N.V →+ W.V)
  (e : ∀ (g : Γ) (x : M.V) (y : N.V), b (M.ρ g x) (N.ρ g y) = W.ρ g (b x y))

/-- The cocycle `(g, h) ↦ b (x g) (g (y h))`. -/
private def cupCocycle (x : Z1 M.ρ) (y : Z1 N.ρ) : Z2 W.ρ :=
  ⟨fun p ↦ b (x.1 p.1) (N.ρ p.1 (y.1 p.2)), by
    refine ⟨?_, fun g h k ↦ ?_⟩
    · have h_act : Continuous fun p : Γ × Γ ↦ N.ρ p.1 (y.1 p.2) :=
        N.continuous.comp (continuous_fst.prodMk (y.2.1.comp continuous_snd))
      exact (continuous_of_discreteTopology (f := fun q : M.V × N.V ↦ b q.1 q.2)).comp
        ((x.2.1.comp continuous_fst).prodMk h_act)
    · show b (x.1 (g * h)) (N.ρ (g * h) (y.1 k)) =
        b (x.1 g) (N.ρ g (y.1 (h * k))) - b (x.1 g) (N.ρ g (y.1 h)) +
          W.ρ g (b (x.1 h) (N.ρ h (y.1 k)))
      rw [← e, x.2.2, y.2.2, map_mul, Module.End.mul_apply]
      simp only [map_add, AddMonoidHom.add_apply]
      abel⟩

/-- The cup product `Z¹(M) × Z¹(N) → H²(W)` of an equivariant biadditive pairing. -/
def cupProduct : Z1 M.ρ →+ Z1 N.ρ →+ W.H2 :=
  AddMonoidHom.mk'
    (fun x ↦ AddMonoidHom.mk'
      (fun y ↦ (Submodule.Quotient.mk (cupCocycle W M N b e x y) : W.H2))
      fun y y' ↦ congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p ↦ by
        show b (x.1 p.1) (N.ρ p.1 (y.1 p.2 + y'.1 p.2)) =
          b (x.1 p.1) (N.ρ p.1 (y.1 p.2)) + b (x.1 p.1) (N.ρ p.1 (y'.1 p.2))
        rw [map_add, map_add])))
    fun x x' ↦ AddMonoidHom.ext fun y ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p ↦ by
        show b (x.1 p.1 + x'.1 p.1) (N.ρ p.1 (y.1 p.2)) =
          b (x.1 p.1) (N.ρ p.1 (y.1 p.2)) + b (x'.1 p.1) (N.ρ p.1 (y.1 p.2))
        rw [map_add, AddMonoidHom.add_apply]))

/-- The cup product of the evaluation pairing `Hom(M, Ωˣ) × M → Ωˣ`. -/
abbrev DiscreteModule.evalCup [Finite M] :
    ↥(Z1 M.cartierDual.ρ) →+ ↥(Z1 M.ρ) →+ (unitsModule Γ).H2 :=
  cupProduct (unitsModule Γ) M.cartierDual M (AddMonoidHom.id M.cartierDual.V) fun g f m ↦ by
    show (unitsModule Γ).ρ g (f (M.ρ g⁻¹ (M.ρ g m))) = (unitsModule Γ).ρ g (f m)
    rw [M.ρ.inv_self_apply]

/-- Anticommutativity of the cup product: `x ∪ y + y ∪ x` is the coboundary of
`g ↦ -b (x g) (y g)`. -/
lemma cupProduct_flip {R R' S Γ : Type} [CommRing R] [CommRing R'] [CommRing S] [Group Γ]
    [TopologicalSpace Γ] {W : DiscreteModule S Γ} {M : DiscreteModule R Γ}
    {N : DiscreteModule R' Γ} (b : M.V →+ N.V →+ W.V)
    (h_equivariant : ∀ (g : Γ) (m : M.V) (n : N.V), b (M.ρ g m) (N.ρ g n) = W.ρ g (b m n))
    (x : Z1 M.ρ) (y : Z1 N.ρ) :
    cupProduct W N M b.flip (fun (g : Γ) (n : N.V) (m : M.V) ↦ h_equivariant g m n) y x =
      -cupProduct W M N b h_equivariant x y := by
  have h_prim : Continuous fun g : Γ ↦ -b (x.1 g) (y.1 g) :=
    (continuous_of_discreteTopology (f := fun q : M.V × N.V ↦ -b q.1 q.2)).comp
      (x.2.1.prodMk y.2.1)
  refine (Submodule.Quotient.eq _).mpr ⟨fun g ↦ -b (x.1 g) (y.1 g), h_prim, fun g h ↦ ?_⟩
  show b (M.ρ g (x.1 h)) (y.1 g) - -b (x.1 g) (N.ρ g (y.1 h)) =
    W.ρ g (-b (x.1 h) (y.1 h)) - -b (x.1 (g * h)) (y.1 (g * h)) + -b (x.1 g) (y.1 g)
  rw [x.2.2, y.2.2, map_neg, ← h_equivariant]
  simp only [map_add, AddMonoidHom.add_apply]
  abel

end New

/-! ## Descent from a subgroup of finite index -/

section GaloisDescentSpan

open Submodule

/-- The characters `b ↦ (j q) b` of the `U`-fixed scalars, for `q` running over the cosets of
`j⁻¹ U`, are distinct and hence linearly independent. -/
private lemma linearIndependent_cosetChar {G Γ A : Type*} [Group G] [Group Γ] [Field A]
    [MulSemiringAction G A] (j : Γ →* G) {U : Subgroup G}
    (h_fixer : fixingSubgroup G (MulAction.fixedPoints U A) ≤ U) :
    LinearIndependent A fun (q : Γ ⧸ U.comap j) (b : FixedPoints.submonoid U A) ↦
      j q.out • (b : A) := by
  let χ (q : Γ ⧸ U.comap j) : FixedPoints.submonoid U A →* A :=
    (MulSemiringAction.toRingHom G A (j q.out)).toMonoidHom.comp (Submonoid.subtype _)
  have χ_inj : Function.Injective χ := by
    intro q r h_eq
    have h_mem : j (q.out⁻¹ * r.out) ∈ fixingSubgroup G (MulAction.fixedPoints U A) := by
      refine (mem_fixingSubgroup_iff G).mpr fun b hb ↦ ?_
      have h : j q.out • b = j r.out • b := DFunLike.congr_fun h_eq ⟨b, hb⟩
      rw [map_mul, map_inv, mul_smul, ← h, inv_smul_smul]
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r]
    exact QuotientGroup.eq.mpr (h_fixer h_mem)
  exact (linearIndependent_monoidHom _ A).comp χ χ_inj

/-- Galois descent. Let `τ` be semilinear along `j : Γ →* G`, and `U` of finite index in `G` and
equal to the fixer of its fixed scalars. A vector fixed by `j⁻¹ U` is in the span of the
invariant vectors. -/
lemma New.Period.mem_span_fixed {G Γ A V R : Type*} [Group G] [Group Γ] [Field A]
    [AddCommGroup V] [Module A V] [MulSemiringAction G A] [Semiring R] [Module R V] (j : Γ →* G)
    {U : Subgroup G} [Finite (G ⧸ U)] (τ : Representation R Γ V)
    (h_semilin : ∀ (g : Γ) (a : A) (x : V), τ g (a • x) = (j g • a) • τ g x) {y : V}
    (hy : ∀ g : Γ, j g ∈ U → τ g y = y)
    (h_fixer : fixingSubgroup G (MulAction.fixedPoints U A) ≤ U) :
    y ∈ span A {x : V | ∀ g : Γ, τ g x = x} := by
  classical
  have h_fin : Finite (Γ ⧸ U.comap j) := by
    have h_rel (a b : Γ) (h : QuotientGroup.leftRel (U.comap j) a b) :
        QuotientGroup.leftRel U (j a) (j b) := by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      simpa using h
    refine Finite.of_injective (Quotient.map' j h_rel : Γ ⧸ U.comap j → G ⧸ U) fun q r ↦ ?_
    induction q using QuotientGroup.induction_on with
    | H a =>
      induction r using QuotientGroup.induction_on with
      | H b =>
        intro h
        have h' : (j a)⁻¹ * j b ∈ U := QuotientGroup.eq.mp h
        exact QuotientGroup.eq.mpr (by simpa using h')
  have := Fintype.ofFinite (Γ ⧸ U.comap j)
  by_contra h_not
  -- A linear form that vanishes on the invariant vectors and not on `y`.
  obtain ⟨f, hfy, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h_not inferInstance
  have h_trace (b : FixedPoints.submonoid U A) :
      ∑ q : Γ ⧸ U.comap j, τ q.out ((b : A) • y) ∈ span A {x : V | ∀ g : Γ, τ g x = x} := by
    refine subset_span fun g ↦ ?_
    have h_inv (x : Γ) (u : Γ) (hu : u ∈ U.comap j) :
        τ (x * u) ((b : A) • y) = τ x ((b : A) • y) := by
      have h_b : j u • (b : A) = b := b.2 ⟨j u, hu⟩
      rw [map_mul, Module.End.mul_apply, h_semilin u, h_b, hy u hu]
    rw [map_sum]
    simp only [← Module.End.mul_apply, ← map_mul]
    exact New.sum_mul_out (U.comap j) (fun γ ↦ τ γ ((b : A) • y)) h_inv g
  have h_rel : ∑ q : Γ ⧸ U.comap j,
      f (τ q.out y) • (fun b : FixedPoints.submonoid U A ↦ j q.out • (b : A)) = 0 := by
    funext b
    have h0 : f (∑ q : Γ ⧸ U.comap j, τ q.out ((b : A) • y)) = 0 := by
      have h := Submodule.mem_map_of_mem (f := f) (h_trace b)
      rwa [hfS, Submodule.mem_bot] at h
    rw [map_sum] at h0
    simp only [h_semilin, map_smul, smul_eq_mul] at h0
    rw [Finset.sum_apply, Pi.zero_apply, ← h0]
    exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
  have h_one : f (τ (((1 : Γ) : Γ ⧸ U.comap j)).out y) = 0 :=
    Fintype.linearIndependent_iff.mp (linearIndependent_cosetChar j h_fixer) _ h_rel _
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (U.comap j) 1
  rw [hu, one_mul, hy u u.2] at h_one
  exact hfy h_one

end GaloisDescentSpan

/-! ## Carries on a finite group of characters -/

section Carry

open New

/-- In a finite group embedded in `ℚ/ℤ` there is `γ` such that adding its value to that of `q`
carries exactly when `q ≠ 1`: take the largest representative in `[0, 1)`. -/
lemma New.exists_carry_eq_one_sub_ite {Q : Type*} [Group Q] [Finite Q] [DecidableEq Q]
    (f : Q →* Multiplicative QZ) (hf : Function.Injective f) :
    ∃ γ : Q, ∀ q : Q, QZ.carry (f q).toAdd (f γ).toAdd = 1 - if q = 1 then 1 else 0 := by
  obtain ⟨γ, hγ⟩ : ∃ γ : Q, ∀ q : Q, (f q).toAdd.fracRep ≤ (f γ).toAdd.fracRep :=
    Finite.exists_max fun q ↦ (f q).toAdd.fracRep
  have h_mem (a : QZ) : 0 ≤ a.fracRep ∧ a.fracRep < 1 := by
    rw [← QZ.mk_fracRep a, QZ.fracRep_mk]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have h_zero : (0 : QZ).fracRep = 0 := by
    rw [← map_zero QZ.mk, QZ.fracRep_mk, Int.fract_zero]
  refine ⟨γ, fun q ↦ ?_⟩
  rcases eq_or_ne q 1 with rfl | hq
  · rw [if_pos rfl, sub_self, map_one, toAdd_one, QZ.carry, h_zero, zero_add,
      if_neg (not_le.mpr (h_mem _).2)]
  rw [if_neg hq, sub_zero, QZ.carry, if_pos]
  by_contra h
  rw [not_le] at h
  have h_sum : (f (q * γ)).toAdd.fracRep = (f q).toAdd.fracRep + (f γ).toAdd.fracRep := by
    rw [map_mul, toAdd_mul, QZ.fracRep_add,
      Int.fract_eq_self.mpr ⟨add_nonneg (h_mem _).1 (h_mem _).1, h⟩]
  have h_le := hγ (q * γ)
  have h_q : (f q).toAdd.fracRep = 0 := by linarith [(h_mem (f q).toAdd).1]
  have h_q0 : (f q).toAdd = 0 := by
    rw [← QZ.mk_fracRep (f q).toAdd, h_q, map_zero]
  exact hq (hf ((toAdd_eq_zero.mp h_q0).trans (map_one f).symm))

end Carry

/-! ## Hilbert 90 and Kummer cocycles -/

namespace New

open Function DiscreteUnits QZChar

variable {Γ K Ω : Type _} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  (f : Z1 (unitsRep (Γ := Γ) (Ω := Ω)))

/-- The fixed field of a normal subgroup `U` of `Γ` is Galois over `K`. -/
instance isGalois_fixedFieldOf (U : Subgroup Γ) [U.Normal] : IsGalois K (fixedFieldOf U) where
  to_normal := by
    refine IntermediateField.normal_iff_forall_map_le'.mpr fun σ ↦ ?_
    obtain ⟨g, rfl⟩ := toAlgAut_surjective Γ σ
    rintro _ ⟨y, hy, rfl⟩
    show ∀ u : U, (u : Γ) • (g • y) = g • y
    intro u
    have h_conj : g⁻¹ * (u : Γ) * g ∈ U := Subgroup.Normal.conj_mem' inferInstance _ u.2 g
    have h_y : (g⁻¹ * (u : Γ) * g) • y = y := hy ⟨_, h_conj⟩
    calc (u : Γ) • (g • y) = g • ((g⁻¹ * (u : Γ) * g) • y) := by
          rw [smul_smul, smul_smul]
          congr 1
          group
      _ = g • y := by rw [h_y]

/-- The symbol of a character mod `n` is, up to sign, a cup product with a Kummer cocycle: if
`n a = w` and `z (g, h) = ξ(h) (g a - a)`, then `z = -(ξ / n, w)`. -/
lemma mk_eq_neg_cyclicClass_ofZModCocycle {n : ℕ} [NeZero n]
    {w : ↥(unitsRep (Γ := Γ) (Ω := Ω)).invariants} {a : DiscreteUnits Ω} (ha : n • a = ↑w)
    (ξ : ↥(Z1 (Representation.trivial ℤ Γ (ZMod n)))) (z : Z2 (unitsRep (Γ := Γ) (Ω := Ω)))
    (hz : ∀ g h : Γ, z.val (g, h) = (ξ.val h).val • (unitsRep g a - a)) :
    ⟦z⟧ = -cyclicClass (unitsRep (Γ := Γ) (Ω := Ω)) (ofZModCocycle n ξ) w := by
  -- `n` times the carry is the defect of `ZMod.val` from being additive.
  have h_carry (x y : ZMod n) : QZ.carry (QZ.ofZMod n x) (QZ.ofZMod n y) * (n : ℤ) =
      (x.val : ℤ) + y.val - (x + y).val := by
    have h_frac (v : ZMod n) : (QZ.ofZMod n v).fracRep = (v.val : ℚ) / n := by
      rw [QZ.ofZMod_apply, QZ.fracRep_mk, Int.fract_eq_self]
      have hn : (0 : ℚ) < n := Nat.cast_pos.mpr (NeZero.pos n)
      refine ⟨by positivity, (div_lt_one hn).mpr ?_⟩
      exact_mod_cast ZMod.val_lt v
    have h_floor : QZ.carry (QZ.ofZMod n x) (QZ.ofZMod n y) = (((x.val + y.val) / n : ℕ) : ℤ) := by
      have h_sum : (x.val : ℚ) / n + (y.val : ℚ) / n = (((x.val + y.val : ℕ) : ℤ) : ℚ) / n := by
        push_cast
        ring
      rw [QZ.carry_eq_floor, h_frac, h_frac, h_sum, Rat.floor_intCast_div_natCast]
      norm_cast
    have h_div := Nat.div_add_mod (x.val + y.val) n
    rw [← ZMod.val_add, mul_comm] at h_div
    rw [h_floor]
    omega
  have h_cont : Continuous fun g : Γ ↦ (ξ.val g).val • a :=
    (continuous_of_discreteTopology (f := fun k : ZMod n ↦ k.val • a)).comp ξ.2.1
  refine (Submodule.Quotient.eq _).mpr ⟨fun g ↦ (ξ.val g).val • a, h_cont, fun g h ↦ ?_⟩
  have h_add : ξ.val (g * h) = ξ.val g + ξ.val h := ξ.2.2 g h
  show z.val (g, h) - -(QZ.carry (QZ.ofZMod n (ξ.val g)) (QZ.ofZMod n (ξ.val h)) •
        (w : DiscreteUnits Ω)) =
    unitsRep g ((ξ.val h).val • a) - (ξ.val (g * h)).val • a + (ξ.val g).val • a
  rw [hz, h_add, map_nsmul, sub_neg_eq_add, ← ha, ← natCast_zsmul a n, smul_smul, h_carry,
    sub_smul, add_smul, natCast_zsmul, natCast_zsmul, natCast_zsmul, smul_sub]
  abel

include K

/-- Hilbert's Theorem 90: a continuous 1-cocycle with values in `Ωˣ` is a coboundary. The trace
`∑ f(q) q x` over the cosets of a level of `f` is non-zero for some `x`. -/
lemma hilbert90_unitsRep : ∃ m : DiscreteUnits Ω, ∀ g : Γ, f.val g = unitsRep g m - m := by
  have hf_mul (g h : Γ) : f.val (g * h) = f.val g + unitsRep g (f.val h) := f.2.2 g h
  have hf_one : f.val 1 = 0 := by
    have h := hf_mul 1 1
    rw [mul_one, map_one, Module.End.one_apply] at h
    exact left_eq_add.mp h
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_apply_eq (Γ := Γ) (k := K) (Ω := Ω) (Y := PUnit)
    (f := fun p : Γ × PUnit ↦ f.val p.1) (f.2.1.comp continuous_fst)
  have hfU (u : Γ) (hu : u ∈ U.toSubgroup) : f.val u = 0 := (hU u hu PUnit.unit).trans hf_one
  have : Finite (Γ ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ U.toOpenSubgroup.isOpen
  have := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  have : IsClosed (U.toSubgroup : Set Γ) := U.toOpenSubgroup.isClosed
  have h_li := linearIndependent_cosetChar (A := Ω) (MonoidHom.id Γ) (U := U.toSubgroup)
    (fixingSubgroup_fixedFieldOf (U : Subgroup Γ)).le
  rw [Subgroup.comap_id] at h_li
  obtain ⟨x, hx⟩ : ∃ x : FixedPoints.submonoid U.toSubgroup Ω,
      ∑ q : Γ ⧸ U.toSubgroup, ((f.val q.out).toMul : Ω) * (q.out • (x : Ω)) ≠ 0 := by
    by_contra! h
    have h_rel : ∑ q : Γ ⧸ U.toSubgroup, ((f.val q.out).toMul : Ω) •
        (fun x : FixedPoints.submonoid U.toSubgroup Ω ↦ q.out • (x : Ω)) = 0 := by
      funext x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h x
    exact (f.val _).toMul.ne_zero
      (Fintype.linearIndependent_iff.mp h_li _ h_rel ((1 : Γ) : Γ ⧸ U.toSubgroup))
  let T (γ : Γ) : Ω := ((f.val γ).toMul : Ω) * (γ • (x : Ω))
  have hT_inv (γ : Γ) (u : Γ) (hu : u ∈ U.toSubgroup) : T (γ * u) = T γ := by
    have h_x : u • (x : Ω) = x := x.2 ⟨u, hu⟩
    simp only [T, hf_mul, hfU u hu, map_zero, add_zero, mul_smul, h_x]
  have hT_mul (g γ : Γ) : T (g * γ) = ((f.val g).toMul : Ω) * g • T γ := by
    have h_val : ((f.val (g * γ)).toMul : Ω) =
        ((f.val g).toMul : Ω) * g • ((f.val γ).toMul : Ω) := by
      rw [hf_mul]
      rfl
    simp only [T, h_val, mul_smul, smul_mul', mul_assoc]
  set t : Ω := ∑ q : Γ ⧸ U.toSubgroup, T q.out with ht
  have h_eq (g : Γ) : ((f.val g).toMul : Ω) * g • t = t := by
    rw [ht, Finset.smul_sum, Finset.mul_sum]
    simp only [← hT_mul]
    exact New.sum_mul_out U.toSubgroup T hT_inv g
  have ht0 : t ≠ 0 := hx
  refine ⟨ofNeZero t⁻¹ (inv_ne_zero ht0), fun g ↦ DiscreteUnits.ext ?_⟩
  have h_inv : g • t⁻¹ = (g • t)⁻¹ := map_inv₀ (MulSemiringAction.toRingHom Γ Ω g) t
  show ((f.val g).toMul : Ω) = g • t⁻¹ / t⁻¹
  rw [h_inv, inv_div_inv, eq_div_iff ((smul_ne_zero_iff_ne g).mpr ht0)]
  exact h_eq g

/-- Kummer cocycle: if `Γ` fixes the `n`-th roots of unity and `x` is invariant, `x` has an
`n`-th root `a` and `g ↦ g a - a` is a homomorphism into the roots of unity, the same for all
`n`-th roots of `x`. -/
lemma exists_kummer_cocycle [IsAlgClosed Ω] [CharZero Ω] {n : ℕ} [NeZero n]
    (h_cyc : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) (x : (unitsModule Γ).H0) :
    ∃ᵉ (a : (unitsModule Γ).V) (f : ↥(Z1 (Representation.trivial ℤ Γ (ZMod n)))),
      n • a = x.val ∧
      ∀ b : (unitsModule Γ).V, n • b = x.val → ∀ g : Γ,
        (rootPowHom Ω n).val (f.val g) = unitsRep g b - b := by
  let μ : ZMod n →+ DiscreteUnits Ω := (rootPowHom Ω n).val
  have hμ_inj : Injective μ := (rootPowHom Ω n).property.1
  have h_fix (g : Γ) (y : DiscreteUnits Ω) (hy : n • y = 0) : unitsRep g y = y :=
    cyclotomicCharMod_eq_one_iff.mp (h_cyc g) y hy
  obtain ⟨a, ha⟩ : ∃ a : DiscreteUnits Ω, n • a = x.val :=
    DiscreteUnits.exists_nsmul x.val (NeZero.ne n)
  have h_tors (g : Γ) : n • (unitsRep g a - a) = 0 := by
    have h_x : unitsRep g (x.val : DiscreteUnits Ω) = x.val := x.2 g
    rw [smul_sub, ← map_nsmul, ha, h_x, sub_self]
  have h_mem (g : Γ) : unitsRep g a - a ∈ μ.range :=
    ((rootPowHom Ω n).property.2 _).mpr (h_tors g)
  let E : ZMod n ≃+ μ.range := AddMonoidHom.ofInjective hμ_inj
  let k (g : Γ) : ZMod n := E.symm ⟨unitsRep g a - a, h_mem g⟩
  have hk (g : Γ) : μ (k g) = unitsRep g a - a :=
    congrArg Subtype.val (E.apply_symm_apply ⟨unitsRep g a - a, h_mem g⟩)
  have h_cont : Continuous k := by
    have h_orbit : Continuous fun g : Γ ↦ unitsRep g a :=
      (unitsModule Γ).continuous.comp (continuous_id.prodMk continuous_const)
    have h_diff : Continuous fun g : Γ ↦ unitsRep g a - a :=
      (continuous_of_discreteTopology (f := fun y : DiscreteUnits Ω ↦ y - a)).comp h_orbit
    exact (continuous_of_discreteTopology (f := E.symm)).comp (h_diff.subtype_mk h_mem)
  have hk_mul (g h : Γ) : k (g * h) = k g + k h := by
    refine hμ_inj ?_
    have h_gh : unitsRep g (unitsRep h a - a) = unitsRep h a - a := h_fix g _ (h_tors h)
    rw [map_add, hk, hk, hk, map_mul, Module.End.mul_apply, ← h_gh, map_sub]
    abel
  refine ⟨a, ⟨k, h_cont, hk_mul⟩, ha, fun b hb g ↦ ?_⟩
  have h_ab : unitsRep g (a - b) = a - b := h_fix g _ (by rw [smul_sub, ha, hb, sub_self])
  rw [map_sub, sub_eq_sub_iff_sub_eq_sub] at h_ab
  exact (hk g).trans h_ab

end New

/-! ## Cocycles that vanish on a level -/

section LevelCocycles

namespace New

open DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] (M : DiscreteModule R Γ)

omit [CompactSpace Γ] in
/-- The coboundary of a continuous 1-cochain is a continuous 2-cocycle. -/
private lemma d_mem_Z2 {c : Γ → M.V} (hc : Continuous c) :
    (fun p : Γ × Γ ↦ M.ρ p.1 (c p.2) - c (p.1 * p.2) + c p.1) ∈ Z2 M.ρ := by
  refine ⟨?_, fun g h k ↦ ?_⟩
  · have h_act : Continuous fun p : Γ × Γ ↦ M.ρ p.1 (c p.2) :=
      M.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))
    have h_mul : Continuous fun p : Γ × Γ ↦ c (p.1 * p.2) :=
      hc.comp (continuous_fst.mul continuous_snd)
    exact (continuous_of_discreteTopology
      (f := fun q : M.V × M.V × M.V ↦ q.1 - q.2.1 + q.2.2)).comp
        (h_act.prodMk (h_mul.prodMk (hc.comp continuous_fst)))
  · simp only [map_add, map_sub, map_mul, Module.End.mul_apply, mul_assoc]
    abel

variable (U : OpenSubgroup Γ) [U.toSubgroup.Normal]

/-- Representatives of the cosets of `U`, with `1` for `U` itself. -/
private lemma exists_reps :
    ∃ r : Γ ⧸ U.toSubgroup → Γ, (∀ q, (r q : Γ ⧸ U.toSubgroup) = q) ∧
      ∀ g ∈ U.toSubgroup, r g = 1 := by
  obtain ⟨r, h_one, h_inv, -⟩ := exists_coset_section U
  refine ⟨r, fun q ↦ ?_, h_one⟩
  have h := congrArg (r q • ·) (h_inv q)
  simp only [smul_inv_smul] at h
  refine Eq.symm (h.trans ?_)
  show r q • ((1 : Γ) : Γ ⧸ U.toSubgroup) = (r q : Γ ⧸ U.toSubgroup)
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
private lemma mul_inv_rep_mem {r : Γ ⧸ U.toSubgroup → Γ}
    (hr : ∀ q, (r q : Γ ⧸ U.toSubgroup) = q) (g : Γ) :
    g * (r g)⁻¹ ∈ U.toSubgroup := by
  have h : (r g)⁻¹ * g ∈ U.toSubgroup := QuotientGroup.eq.mp (hr g)
  have h' := Subgroup.Normal.conj_mem inferInstance _ h (r (g : Γ ⧸ U.toSubgroup))
  simpa [mul_assoc] using h'

/-- First step: a cocycle vanishing on `U × U` can be moved to vanish on `U × Γ`. -/
private lemma exists_vanish_left {z : Γ × Γ → M.V} (hz : z ∈ Z2 M.ρ)
    (hUU : ∀ u ∈ U.toSubgroup, ∀ v ∈ U.toSubgroup, z (u, v) = 0) :
    ∃ β : Γ → M.V, Continuous β ∧
      ∀ u ∈ U.toSubgroup, ∀ g : Γ, z (u, g) + (M.ρ u (β g) - β (u * g) + β u) = 0 := by
  obtain ⟨r, hr, hr1⟩ := exists_reps U
  let β (g : Γ) : M.V := z (g * (r g)⁻¹, r g)
  have hr_cont : Continuous fun g : Γ ↦ r g :=
    (continuous_of_discreteTopology (f := r)).comp continuous_quotient_mk'
  refine ⟨β, hz.1.comp ((continuous_id.mul hr_cont.inv).prodMk hr_cont), fun u hu g ↦ ?_⟩
  have h_coset : ((u * g : Γ) : Γ ⧸ U.toSubgroup) = g := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).mpr hu, one_mul]
  have h_βu : β u = 0 := by
    show z (u * (r u)⁻¹, r u) = 0
    rw [hr1 u hu, inv_one, mul_one]
    exact hUU u hu 1 (one_mem _)
  have h_βug : β (u * g) = z (u, g) + M.ρ u (β g) := by
    have key := hz.2 u (g * (r g)⁻¹) (r g)
    rw [hUU u hu _ (mul_inv_rep_mem U hr g), sub_zero, inv_mul_cancel_right] at key
    show z (u * g * (r (u * g : Γ))⁻¹, r (u * g : Γ)) = _
    rw [h_coset, mul_assoc]
    exact key
  rw [h_βug, h_βu]
  abel

/-- Second step: if moreover `H¹(U, M) = 0`, a cocycle vanishing on `U × Γ` can be moved to
vanish on `Γ × U` as well. -/
private lemma exists_vanish_right {z : Γ × Γ → M.V} (hz : z ∈ Z2 M.ρ)
    (hU : ∀ u ∈ U.toSubgroup, ∀ g : Γ, z (u, g) = 0)
    (hH1 : ∀ η : Z1 (M.restrictTo U.toSubgroup).ρ,
      ∃ m : M.V, ∀ u : U.toSubgroup, η.val u = M.ρ u m - m) :
    ∃ m : Γ → M.V, Continuous m ∧
      (∀ u ∈ U.toSubgroup, ∀ g : Γ, z (u, g) + (M.ρ u (m g) - m (u * g) + m u) = 0) ∧
      ∀ g : Γ, ∀ u ∈ U.toSubgroup, z (g, u) + (M.ρ g (m u) - m (g * u) + m g) = 0 := by
  classical
  obtain ⟨r, hr, hr1⟩ := exists_reps U
  have h_I (u : Γ) (hu : u ∈ U.toSubgroup) (h k : Γ) : z (u * h, k) = M.ρ u (z (h, k)) := by
    rw [hz.2 u h k, hU u hu, hU u hu, sub_zero, zero_add]
  have h_conj (g u : Γ) (hu : u ∈ U.toSubgroup) : g⁻¹ * u * g ∈ U.toSubgroup :=
    Subgroup.Normal.conj_mem' inferInstance u hu g
  -- `v ↦ z (g, g⁻¹ v g)` is a 1-cocycle on `U`.
  have h_H1 (g : Γ) : ∃ m : M.V, ∀ v ∈ U.toSubgroup,
      z (g, g⁻¹ * v * g) = M.ρ v m - m := by
    have h_cont : Continuous fun v : U.toSubgroup ↦ z (g, g⁻¹ * (v : Γ) * g) :=
      hz.1.comp (continuous_const.prodMk
        ((continuous_const.mul continuous_subtype_val).mul continuous_const))
    have h_coc (v w : U.toSubgroup) : z (g, g⁻¹ * ((v * w : U.toSubgroup) : Γ) * g) =
        z (g, g⁻¹ * (v : Γ) * g) + M.ρ v (z (g, g⁻¹ * (w : Γ) * g)) := by
      have h := hz.2 g (g⁻¹ * (v : Γ) * g) (g⁻¹ * (w : Γ) * g)
      rw [hU _ (h_conj g v v.2), map_zero, add_zero,
        show g * (g⁻¹ * (v : Γ) * g) = (v : Γ) * g by group, h_I _ v.2] at h
      rw [show g⁻¹ * ((v * w : U.toSubgroup) : Γ) * g =
          (g⁻¹ * (v : Γ) * g) * (g⁻¹ * (w : Γ) * g) by rw [Subgroup.coe_mul]; group, h]
      abel
    obtain ⟨m, hm⟩ := hH1 ⟨fun v ↦ z (g, g⁻¹ * (v : Γ) * g), h_cont, h_coc⟩
    exact ⟨m, fun v hv ↦ hm ⟨v, hv⟩⟩
  choose m₁ hm₁ using h_H1
  let m₀ (q : Γ ⧸ U.toSubgroup) : M.V :=
    if q = ((1 : Γ) : Γ ⧸ U.toSubgroup) then 0 else m₁ (r q)
  have hm₀ (q : Γ ⧸ U.toSubgroup) (v : Γ) (hv : v ∈ U.toSubgroup) :
      z (r q, (r q)⁻¹ * v * r q) = M.ρ v (m₀ q) - m₀ q := by
    by_cases hq : q = ((1 : Γ) : Γ ⧸ U.toSubgroup)
    · simp only [m₀, if_pos hq, map_zero, sub_zero]
      rw [hq, hr1 1 (one_mem _)]
      exact hU 1 (one_mem _) _
    · simp only [m₀, if_neg hq]
      exact hm₁ _ v hv
  let m (g : Γ) : M.V := M.ρ (g * (r g)⁻¹) (m₀ g)
  have hr_cont : Continuous fun g : Γ ↦ r g :=
    (continuous_of_discreteTopology (f := r)).comp continuous_quotient_mk'
  have hm_cont : Continuous m :=
    M.continuous.comp ((continuous_id.mul hr_cont.inv).prodMk
      ((continuous_of_discreteTopology (f := m₀)).comp continuous_quotient_mk'))
  have h_left (u : Γ) (hu : u ∈ U.toSubgroup) (g : Γ) :
      ((u * g : Γ) : Γ ⧸ U.toSubgroup) = g := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).mpr hu, one_mul]
  have h_right (g u : Γ) (hu : u ∈ U.toSubgroup) :
      ((g * u : Γ) : Γ ⧸ U.toSubgroup) = g := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).mpr hu, mul_one]
  have hm_U (u : Γ) (hu : u ∈ U.toSubgroup) : m u = 0 := by
    have h : (u : Γ ⧸ U.toSubgroup) = ((1 : Γ) : Γ ⧸ U.toSubgroup) :=
      (QuotientGroup.eq_one_iff u).mpr hu
    simp only [m, m₀, if_pos h, map_zero]
  have hm_left (u : Γ) (hu : u ∈ U.toSubgroup) (g : Γ) : m (u * g) = M.ρ u (m g) := by
    simp only [m, h_left u hu, mul_assoc, map_mul, Module.End.mul_apply]
  have hm_right (g u : Γ) (hu : u ∈ U.toSubgroup) :
      m (g * u) = M.ρ (g * u * g⁻¹) (m g) := by
    simp only [m, h_right g u hu]
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  refine ⟨m, hm_cont, fun u hu g ↦ ?_, fun g u hu ↦ ?_⟩
  · rw [hU u hu, hm_left u hu, hm_U u hu]
    abel
  have hz_gu : z (g, u) = M.ρ (g * u * g⁻¹) (m g) - m g := by
    have hu₀ := mul_inv_rep_mem U hr g
    have hv : r g * u * (r g)⁻¹ ∈ U.toSubgroup :=
      Subgroup.Normal.conj_mem inferInstance u hu _
    have h1 := h_I _ hu₀ (r g) u
    rw [inv_mul_cancel_right] at h1
    have h2 := hm₀ (g : Γ ⧸ U.toSubgroup) _ hv
    rw [show (r g)⁻¹ * (r (g : Γ ⧸ U.toSubgroup) * u * (r g)⁻¹) * r g = u by group] at h2
    have h3 : M.ρ (g * (r g)⁻¹) (M.ρ (r g * u * (r g)⁻¹) (m₀ g)) =
        M.ρ (g * u * g⁻¹) (m g) := by
      simp only [m, ← Module.End.mul_apply, ← map_mul]
      congr 2
      group
    rw [h1, h2, map_sub, h3]
  rw [hz_gu, hm_U u hu, map_zero, hm_right g u hu]
  abel

end New

namespace New

open DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] (M : DiscreteModule R Γ) (χ : QZChar Γ)

/-- Last step: a cocycle vanishing whenever an argument is in `U = ker χ` is
`-carry(χ g, χ h) • s` up to a coboundary. -/
private lemma exists_symbol_of_vanish {z : Γ × Γ → M.V} (hz : z ∈ Z2 M.ρ)
    (hU1 : ∀ u ∈ QZChar.ker χ, ∀ g : Γ, z (u, g) = 0)
    (hU2 : ∀ g : Γ, ∀ u ∈ QZChar.ker χ, z (g, u) = 0) :
    ∃ s : M.H0, ∃ B : Γ → M.V, Continuous B ∧ ∀ g h : Γ,
      z (g, h) + QZ.carry (χ.val g) (χ.val h) • (s : M.V) =
        M.ρ g (B h) - B (g * h) + B g := by
  classical
  let U : OpenSubgroup Γ := OpenSubgroup.mk (QZChar.ker χ) (QZChar.isOpen_ker χ)
  have : U.toSubgroup.Normal := MonoidHom.normal_ker (QZChar.toHom χ)
  have := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  obtain ⟨r, hr, hr1⟩ := exists_reps U
  let f : Γ ⧸ U.toSubgroup →* Multiplicative QZ := QuotientGroup.kerLift (QZChar.toHom χ)
  obtain ⟨γ, hγ⟩ : ∃ γ : Γ ⧸ U.toSubgroup, ∀ q : Γ ⧸ U.toSubgroup,
      QZ.carry (f q).toAdd (f γ).toAdd = 1 - if q = 1 then 1 else 0 :=
    exists_carry_eq_one_sub_ite f (QuotientGroup.kerLift_injective (QZChar.toHom χ))
  -- `z` depends only on the cosets of its two arguments.
  have h_I (u : Γ) (hu : u ∈ U.toSubgroup) (h k : Γ) : z (u * h, k) = M.ρ u (z (h, k)) := by
    rw [hz.2 u h k, hU1 u hu, hU1 u hu, sub_zero, zero_add]
  have h_rinv (g h u : Γ) (hu : u ∈ U.toSubgroup) : z (g, h * u) = z (g, h) := by
    have h0 := hz.2 g h u
    rw [hU2 _ u hu, hU2 h u hu, map_zero, add_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have h_linv (g u k : Γ) (hu : u ∈ U.toSubgroup) : z (g * u, k) = z (g, k) := by
    rw [hz.2 g u k, hU2 g u hu, hU1 u hu, map_zero, add_zero, sub_zero,
      show u * k = k * (k⁻¹ * u * k) by group]
    exact h_rinv g k _ (Subgroup.Normal.conj_mem' inferInstance u hu k)
  have h_coset_left (g g' k : Γ) (h : (g : Γ ⧸ U.toSubgroup) = g') : z (g', k) = z (g, k) := by
    have h' := h_linv g (g⁻¹ * g') k (QuotientGroup.eq.mp h)
    rwa [mul_inv_cancel_left] at h'
  have h_coset_right (g k k' : Γ) (h : (k : Γ ⧸ U.toSubgroup) = k') : z (g, k') = z (g, k) := by
    have h' := h_rinv g k (k⁻¹ * k') (QuotientGroup.eq.mp h)
    rwa [mul_inv_cancel_left] at h'
  let c : Γ := r γ
  have hc : (c : Γ ⧸ U.toSubgroup) = γ := hr γ
  let Φ (q : Γ ⧸ U.toSubgroup) : M.V := z (r q, c)
  have hΦ (g : Γ) : z (g, c) = Φ g := h_coset_left _ _ _ (hr g)
  have hΦ1 : Φ 1 = 0 := by
    have h : r (1 : Γ ⧸ U.toSubgroup) = 1 := hr1 1 (one_mem _)
    show z (r 1, c) = 0
    rw [h]
    exact hU1 1 (one_mem _) c
  let s : M.V := ∑ q, Φ q
  -- `s` is invariant: sum the cocycle identity for `(g, r p, c)` over `p`.
  have hs (g : Γ) : M.ρ g s = s := by
    have h_p (p : Γ ⧸ U.toSubgroup) :
        Φ (g * p) = z (g, r (p * γ)) - z (g, r p) + M.ρ g (Φ p) := by
      have h1 : z (g * r p, c) = Φ (g * p) := by
        rw [hΦ, QuotientGroup.mk_mul, hr]
      have h2 : z (g, r p * c) = z (g, r (p * γ)) := by
        refine h_coset_right g _ _ ?_
        rw [QuotientGroup.mk_mul, hr, hr, hc]
      rw [← h1, ← h2]
      exact hz.2 g (r p) c
    have h_sum := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ ↦ h_p p
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum,
      show ∑ p : Γ ⧸ U.toSubgroup, Φ (g * p) = s from
        Equiv.sum_comp (Equiv.mulLeft (g : Γ ⧸ U.toSubgroup)) Φ,
      show ∑ p : Γ ⧸ U.toSubgroup, z (g, r (p * γ)) = ∑ p, z (g, r p) from
        Equiv.sum_comp (Equiv.mulRight γ) fun p ↦ z (g, r p),
      sub_self, zero_add] at h_sum
    exact h_sum.symm
  -- Every coset reaches `U` by repeated multiplication with `γ`.
  have h_reach (q : Γ ⧸ U.toSubgroup) : ∃ k : ℕ, q * γ ^ k = 1 := by
    obtain ⟨t, ht, h_min⟩ := Finset.exists_min_image
      (Finset.univ.filter fun t ↦ ∃ k : ℕ, t = q * γ ^ k) (fun t ↦ (f t).toAdd.fracRep)
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, by simp⟩⟩
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp ht).2
    refine ⟨k, by_contra fun hne ↦ ?_⟩
    have h_next := h_min (q * γ ^ (k + 1))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k + 1, rfl⟩)
    have h_carry := hγ (q * γ ^ k)
    rw [if_neg hne, sub_zero] at h_carry
    have h_cast := QZ.cast_carry (f (q * γ ^ k)).toAdd (f γ).toAdd
    rw [h_carry, ← toAdd_mul, ← map_mul, mul_assoc, ← pow_succ] at h_cast
    have h_lt : (f γ).toAdd.fracRep < 1 := by
      rw [← QZ.mk_fracRep (f γ).toAdd, QZ.fracRep_mk]
      exact Int.fract_lt_one _
    push_cast at h_cast
    linarith
  let n (q : Γ ⧸ U.toSubgroup) : ℕ := Nat.find (h_reach q)
  let B (q : Γ ⧸ U.toSubgroup) : M.V := ∑ k ∈ Finset.range (n q), Φ (q * γ ^ k)
  have hn1 : n 1 = 0 := (Nat.find_eq_zero (h_reach 1)).mpr (by simp)
  have hB1 : B 1 = 0 := by simp only [B, hn1, Finset.range_zero, Finset.sum_empty]
  have hB_step (q : Γ ⧸ U.toSubgroup) (hq : q ≠ 1) : B q = Φ q + B (q * γ) := by
    have hn : n q = n (q * γ) + 1 := by
      refine (Nat.find_eq_iff (h_reach q)).mpr ⟨?_, fun j hj ↦ ?_⟩
      · rw [pow_succ', ← mul_assoc]
        exact Nat.find_spec (h_reach (q * γ))
      · cases j with
        | zero => simpa using hq
        | succ i =>
          rw [pow_succ', ← mul_assoc]
          exact Nat.find_min (h_reach (q * γ)) (Nat.lt_of_succ_lt_succ hj)
    simp only [B, hn, Finset.sum_range_succ', pow_zero, mul_one, pow_succ', ← mul_assoc]
    exact add_comm _ _
  have hB_all (q : Γ ⧸ U.toSubgroup) : B q = Φ q + B (q * γ) - if q = 1 then B γ else 0 := by
    split_ifs with hq
    · rw [hq, hB1, hΦ1, one_mul, zero_add, sub_self]
    · rw [sub_zero]
      exact hB_step q hq
  have hBγ : B γ = s := by
    have h_sum := Finset.sum_congr (s₁ := Finset.univ) rfl fun q _ ↦ hB_all q
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      show ∑ q : Γ ⧸ U.toSubgroup, B (q * γ) = ∑ q, B q from Equiv.sum_comp (Equiv.mulRight γ) B,
      Finset.sum_ite_eq' Finset.univ (1 : Γ ⧸ U.toSubgroup), if_pos (Finset.mem_univ _)] at h_sum
    have h0 : s - B γ = 0 := by
      have h := sub_eq_zero.mpr h_sum.symm
      rw [show ∑ q, Φ q + ∑ q, B q - B γ - ∑ q, B q = s - B γ by simp only [s]; abel] at h
      exact h
    exact (sub_eq_zero.mp h0).symm
  have hB_cont : Continuous fun g : Γ ↦ B g :=
    (continuous_of_discreteTopology (f := B)).comp continuous_quotient_mk'
  refine ⟨⟨s, hs⟩, fun g ↦ B g, hB_cont, fun g h ↦ ?_⟩
  -- The difference `e` of the two sides is a cocycle vanishing against `U` and against `c`.
  let e (p : Γ × Γ) : M.V := z p + QZ.carry (χ.val p.1) (χ.val p.2) • s -
    (M.ρ p.1 (B p.2) - B (p.1 * p.2 : Γ) + B p.1)
  have he : e ∈ Z2 M.ρ :=
    (Z2 M.ρ).sub_mem ((Z2 M.ρ).add_mem hz (carry_smul_mem_Z2 M.ρ χ ⟨s, hs⟩))
      (d_mem_Z2 M hB_cont)
  have he_U (g u : Γ) (hu : u ∈ U.toSubgroup) : e (g, u) = 0 := by
    have hχu : χ.val u = 0 := (QZChar.mem_ker_iff χ).mp hu
    have h_carry : QZ.carry (χ.val g) 0 = 0 := by
      have h0 : (0 : QZ).fracRep = 0 := by
        rw [← map_zero QZ.mk, QZ.fracRep_mk, Int.fract_zero]
      have h1 : (χ.val g).fracRep < 1 := by
        rw [← QZ.mk_fracRep (χ.val g), QZ.fracRep_mk]
        exact Int.fract_lt_one _
      rw [QZ.carry, h0, add_zero, if_neg (not_le.mpr h1)]
    have hu1 : (u : Γ ⧸ U.toSubgroup) = 1 := (QuotientGroup.eq_one_iff u).mpr hu
    show z (g, u) + QZ.carry (χ.val g) (χ.val u) • s -
      (M.ρ g (B u) - B (g * u : Γ) + B g) = 0
    rw [hU2 g u hu, hχu, h_carry, QuotientGroup.mk_mul, hu1, mul_one, hB1, map_zero,
      zero_smul]
    abel
  have he_c (g : Γ) : e (g, c) = 0 := by
    have h_carry : QZ.carry (χ.val g) (χ.val c) =
        1 - if (g : Γ ⧸ U.toSubgroup) = 1 then 1 else 0 := by
      have h_c : χ.val c = (f γ).toAdd := by rw [← hc]; rfl
      rw [h_c]
      exact hγ g
    show z (g, c) + QZ.carry (χ.val g) (χ.val c) • s -
      (M.ρ g (B c) - B (g * c : Γ) + B g) = 0
    rw [hΦ, h_carry, QuotientGroup.mk_mul, hc, hBγ, hs, hB_all (g : Γ ⧸ U.toSubgroup), hBγ,
      sub_smul, one_smul, ite_smul, one_smul, zero_smul]
    abel
  have he_mul (g h k : Γ) (hk : ∀ g', e (g', k) = 0) : e (g, h * k) = e (g, h) := by
    have h0 := he.2 g h k
    rw [hk, hk, map_zero, add_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have he_pow (k : ℕ) : e (g, h * c ^ k) = e (g, h) := by
    induction k with
    | zero => rw [pow_zero, mul_one]
    | succ k ih => rw [pow_succ, ← mul_assoc, he_mul g _ c he_c, ih]
  have he0 : e (g, h) = 0 := by
    rw [← he_pow (n h)]
    refine he_U g _ ((QuotientGroup.eq_one_iff _).mp ?_)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, hc]
    exact Nat.find_spec (h_reach h)
  exact sub_eq_zero.mp he0

/-- A class that vanishes on `ker χ` is a symbol of `χ`, if `H¹(ker χ, M) = 0`. -/
private lemma exists_eq_cyclicClass_of_resH2
    (hH1 : ∀ η : Z1 (M.restrictTo (QZChar.ker χ)).ρ,
      ∃ m : M.V, ∀ u : QZChar.ker χ, η.val u = M.ρ u m - m)
    (x : M.H2) (hx : M.resH2 (QZChar.ker χ) x = 0) :
    ∃ s : M.H0, x = cyclicClass M.ρ χ s := by
  classical
  let U : OpenSubgroup Γ := OpenSubgroup.mk (QZChar.ker χ) (QZChar.isOpen_ker χ)
  have : U.toSubgroup.Normal := MonoidHom.normal_ker (QZChar.toHom χ)
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨c, hc_cont, hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
  have h_res (u v : U.toSubgroup) : z (u, v) = M.ρ u (c v) - c (u * v) + c u := hc u v
  -- Extend the primitive on `U` by zero.
  let c' (g : Γ) : M.V := if h : g ∈ U.toSubgroup then c ⟨g, h⟩ else 0
  have hc'_cont : Continuous c' := by
    refine continuous_iff_continuousAt.mpr fun g ↦ ?_
    by_cases hg : g ∈ U.toSubgroup
    · have h_on : ContinuousOn c' (U.toSubgroup : Set Γ) := by
        rw [continuousOn_iff_continuous_restrict]
        have h_eq : (U.toSubgroup : Set Γ).restrict c' = c := funext fun u ↦ dif_pos u.2
        rw [h_eq]
        exact hc_cont
      exact h_on.continuousAt (U.isOpen.mem_nhds hg)
    · refine (continuousAt_const (y := (0 : M.V))).congr ?_
      filter_upwards [U.isClosed.isOpen_compl.mem_nhds hg] with g' hg'
      exact (dif_neg hg').symm
  have hc' (u : Γ) (hu : u ∈ U.toSubgroup) : c' u = c ⟨u, hu⟩ := dif_pos hu
  let z₁ (p : Γ × Γ) : M.V := z p - (M.ρ p.1 (c' p.2) - c' (p.1 * p.2) + c' p.1)
  have hz₁ : z₁ ∈ Z2 M.ρ := (Z2 M.ρ).sub_mem hz (d_mem_Z2 M hc'_cont)
  have hz₁U (u : Γ) (hu : u ∈ U.toSubgroup) (v : Γ) (hv : v ∈ U.toSubgroup) : z₁ (u, v) = 0 := by
    show z (u, v) - (M.ρ u (c' v) - c' (u * v) + c' u) = 0
    rw [hc' u hu, hc' v hv, hc' _ (mul_mem hu hv)]
    exact sub_eq_zero.mpr (h_res ⟨u, hu⟩ ⟨v, hv⟩)
  obtain ⟨β, hβ_cont, hβ⟩ := exists_vanish_left M U hz₁ hz₁U
  let z₂ (p : Γ × Γ) : M.V := z₁ p + (M.ρ p.1 (β p.2) - β (p.1 * p.2) + β p.1)
  have hz₂ : z₂ ∈ Z2 M.ρ := (Z2 M.ρ).add_mem hz₁ (d_mem_Z2 M hβ_cont)
  obtain ⟨m, hm_cont, hm1, hm2⟩ := exists_vanish_right M U hz₂ hβ hH1
  let z₃ (p : Γ × Γ) : M.V := z₂ p + (M.ρ p.1 (m p.2) - m (p.1 * p.2) + m p.1)
  have hz₃ : z₃ ∈ Z2 M.ρ := (Z2 M.ρ).add_mem hz₂ (d_mem_Z2 M hm_cont)
  obtain ⟨s, B, hB_cont, hB⟩ := exists_symbol_of_vanish M χ hz₃ hm1 hm2
  refine ⟨-s, ?_⟩
  let E (g : Γ) : M.V := B g - m g - β g + c' g
  have hE_cont : Continuous E :=
    (continuous_of_discreteTopology
      (f := fun q : M.V × M.V × M.V × M.V ↦ q.1 - q.2.1 - q.2.2.1 + q.2.2.2)).comp
        (hB_cont.prodMk (hm_cont.prodMk (hβ_cont.prodMk hc'_cont)))
  refine (Submodule.Quotient.eq _).mpr ⟨E, hE_cont, fun g h ↦ ?_⟩
  show z (g, h) - QZ.carry (χ.val g) (χ.val h) • (-(s : M.V)) =
    M.ρ g (E h) - E (g * h) + E g
  have h3 := hB g h
  simp only [z₃, z₂, z₁] at h3
  rw [smul_neg, sub_neg_eq_add]
  simp only [E, map_add, map_sub]
  linear_combination (norm := abel) h3

/-- A vanishing symbol `(χ, w)` makes `w` a norm from `U = ker χ`, if `H¹(U, M) = 0`. -/
private lemma exists_corestrictH0_eq (U : OpenSubgroup Γ) (hU : U.toSubgroup = QZChar.ker χ)
    (hH1 : ∀ η : Z1 (M.restrictTo U.toSubgroup).ρ,
      ∃ m : M.V, ∀ u : U.toSubgroup, η.val u = M.ρ u m - m)
    (w : M.H0) (hw : cyclicClass M.ρ χ w = 0) :
    ∃ y : (M.restrictTo U.toSubgroup).H0, M.corestrictH0 U y = w.val := by
  classical
  have : U.toSubgroup.Normal := hU ▸ MonoidHom.normal_ker (QZChar.toHom χ)
  have := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  have hχU (u : Γ) (hu : u ∈ U.toSubgroup) : χ.val u = 0 :=
    (QZChar.mem_ker_iff χ).mp (hU ▸ hu)
  have h_frac0 : (0 : QZ).fracRep = 0 := by rw [← map_zero QZ.mk, QZ.fracRep_mk, Int.fract_zero]
  have h_lt (a : QZ) : a.fracRep < 1 := by
    rw [← QZ.mk_fracRep a, QZ.fracRep_mk]
    exact Int.fract_lt_one _
  have h_carry0 (a : QZ) : QZ.carry a 0 = 0 ∧ QZ.carry 0 a = 0 := by
    constructor
    · rw [QZ.carry, h_frac0, add_zero, if_neg (not_le.mpr (h_lt a))]
    · rw [QZ.carry, h_frac0, zero_add, if_neg (not_le.mpr (h_lt a))]
  obtain ⟨a, ha_cont, ha⟩ := (Submodule.Quotient.mk_eq_zero _).mp hw
  have h_rel (g h : Γ) : QZ.carry (χ.val g) (χ.val h) • (w : M.V) =
      M.ρ g (a h) - a (g * h) + a g := ha g h
  have hw_inv (g : Γ) : M.ρ g (w : M.V) = w := w.2 g
  -- On `U` the primitive is a cocycle; remove its coboundary.
  have h_coc (u v : U.toSubgroup) : a ((u * v : U.toSubgroup) : Γ) = a u + M.ρ u (a v) := by
    have h := h_rel u v
    rw [hχU u u.2, (h_carry0 _).2, zero_smul] at h
    rw [Subgroup.coe_mul]
    linear_combination (norm := abel) h
  obtain ⟨m, hm⟩ := hH1 ⟨fun u ↦ a u, ha_cont.comp continuous_subtype_val, h_coc⟩
  let a' (g : Γ) : M.V := a g - (M.ρ g m - m)
  have h_rel' (g h : Γ) : QZ.carry (χ.val g) (χ.val h) • (w : M.V) =
      M.ρ g (a' h) - a' (g * h) + a' g := by
    rw [h_rel]
    simp only [a', map_sub, map_mul, Module.End.mul_apply]
    abel
  have ha'U (u : Γ) (hu : u ∈ U.toSubgroup) : a' u = 0 := sub_eq_zero.mpr (hm ⟨u, hu⟩)
  have h_left (u : Γ) (hu : u ∈ U.toSubgroup) (h : Γ) : a' (u * h) = M.ρ u (a' h) := by
    have h0 := h_rel' u h
    rw [hχU u hu, (h_carry0 _).2, zero_smul, ha'U u hu, add_zero] at h0
    exact (sub_eq_zero.mp h0.symm).symm
  have h_right (g u : Γ) (hu : u ∈ U.toSubgroup) : a' (g * u) = a' g := by
    have h0 := h_rel' g u
    rw [hχU u hu, (h_carry0 _).1, zero_smul, ha'U u hu, map_zero, zero_sub,
      neg_add_eq_sub] at h0
    exact (sub_eq_zero.mp h0.symm).symm
  have h_fix (u : Γ) (hu : u ∈ U.toSubgroup) (h : Γ) : M.ρ u (a' h) = a' h := by
    rw [← h_left u hu, show u * h = h * (h⁻¹ * u * h) by group]
    exact h_right h _ (Subgroup.Normal.conj_mem' inferInstance u hu h)
  obtain ⟨r, hr, -⟩ := exists_reps U
  let f : Γ ⧸ U.toSubgroup →* Multiplicative QZ :=
    QuotientGroup.lift U.toSubgroup (QZChar.toHom χ) hU.le
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H g => exact (QuotientGroup.eq_one_iff g).mpr (hU.ge hq)
  obtain ⟨γ, hγ⟩ : ∃ γ : Γ ⧸ U.toSubgroup, ∀ q : Γ ⧸ U.toSubgroup,
      QZ.carry (f q).toAdd (f γ).toAdd = 1 - if q = 1 then 1 else 0 :=
    exists_carry_eq_one_sub_ite f hf_inj
  let c : Γ := r γ
  have hc : (c : Γ ⧸ U.toSubgroup) = γ := hr γ
  let y : M.V := w - a' c
  have hy (u : U.toSubgroup) : M.ρ u y = y := by
    simp only [y, map_sub, hw_inv, h_fix u u.2]
  -- `a'` depends only on the coset.
  have h_coset (g g' : Γ) (h : (g : Γ ⧸ U.toSubgroup) = g') : a' g' = a' g := by
    have h' := h_right g (g⁻¹ * g') (QuotientGroup.eq.mp h)
    rwa [mul_inv_cancel_left] at h'
  refine ⟨⟨y, hy⟩, ?_⟩
  have h_p (p : Γ ⧸ U.toSubgroup) :
      (w : M.V) - (if p = 1 then (w : M.V) else 0) =
        M.ρ (r p) (a' c) - a' (r (p * γ)) + a' (r p) := by
    have h_carry : QZ.carry (χ.val (r p)) (χ.val c) = 1 - if p = 1 then 1 else 0 := by
      have h1 : χ.val (r p) = (f p).toAdd := congrArg (fun q ↦ (f q).toAdd) (hr p)
      have h2 : χ.val c = (f γ).toAdd := congrArg (fun q ↦ (f q).toAdd) hc
      rw [h1, h2]
      exact hγ p
    have h3 : a' (r p * c) = a' (r (p * γ)) := by
      refine h_coset _ _ ?_
      rw [QuotientGroup.mk_mul, hr, hr, hc]
    have h := h_rel' (r p) c
    rwa [h_carry, h3, sub_smul, one_smul, ite_smul, one_smul, zero_smul] at h
  have h_sum := Finset.sum_congr (s₁ := Finset.univ) rfl fun p _ ↦ h_p p
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ (1 : Γ ⧸ U.toSubgroup), if_pos (Finset.mem_univ _),
    show ∑ p : Γ ⧸ U.toSubgroup, a' (r (p * γ)) = ∑ p, a' (r p) from
      Equiv.sum_comp (Equiv.mulRight γ) fun p ↦ a' (r p), sub_add_cancel] at h_sum
  have h_out (p : Γ ⧸ U.toSubgroup) : M.ρ p.out y = M.ρ (r p) y := by
    have h : (r p)⁻¹ * p.out ∈ U.toSubgroup :=
      QuotientGroup.eq.mp ((hr p).trans (QuotientGroup.out_eq' p).symm)
    have h' : M.ρ ((r p)⁻¹ * p.out) y = y := hy ⟨_, h⟩
    conv_lhs => rw [← mul_inv_cancel_left (r p) p.out, map_mul, Module.End.mul_apply, h']
  have h_norm : M.corestrictH0 U ⟨y, hy⟩ = ∑ p : Γ ⧸ U.toSubgroup, M.ρ p.out y :=
    sum_funModule_apply U.toSubgroup _
  rw [h_norm, Finset.sum_congr rfl fun p _ ↦ h_out p]
  simp only [y, map_sub, hw_inv]
  rw [Finset.sum_sub_distrib, ← h_sum]
  abel

end New

end LevelCocycles

/-!
## Symbols of cyclic extensions and norms
-/

section CyclicNorm

namespace New

open QZChar DiscreteUnits DiscreteModule Function

variable {Γ K Ω L : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] [Field L] [Algebra K L] [Algebra L Ω]
  [IsScalarTower K L Ω]

include K in
/-- A closed subgroup that is the fixer of `L` is the Galois group of `Ω / L`. -/
lemma IsProGalois.of_fixingSubgroup_eq {U : Subgroup Γ}
    (hU : fixingSubgroup Γ (Set.range (algebraMap L Ω)) = U) [IsClosed (U : Set Γ)] :
    IsProGalois U L Ω := by
  have h_sub : IsProGalois U (fixedFieldOf U) Ω := inferInstance
  subst hU
  refine { IsGalois.tower_top_of_isGalois K L Ω, h_sub with
    commutes.smul_comm := fun u l y ↦ ?_, isInvariant.isInvariant := fun y hy ↦ ?_ }
  · have h_l : (u : Γ) • algebraMap L Ω l = algebraMap L Ω l :=
      (mem_fixingSubgroup_iff Γ).mp u.2 _ ⟨l, rfl⟩
    show (u : Γ) • (l • y) = l • ((u : Γ) • y)
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', h_l]
  · have h_field : fixedFieldOf (fixingSubgroup Γ (Set.range (algebraMap L Ω))) =
        (IsScalarTower.toAlgHom K L Ω).fieldRange :=
      fixedFieldOf_fixingSubgroup (IsScalarTower.toAlgHom K L Ω).fieldRange
    have h_mem : y ∈ fixedFieldOf (fixingSubgroup Γ (Set.range (algebraMap L Ω))) := hy
    rw [h_field] at h_mem
    exact h_mem

include K in
/-- Hilbert 90 for the level of a character, in the form used for symbols. -/
private lemma hilbert90_level (U : OpenSubgroup Γ)
    (η : Z1 ((unitsModule Γ).restrictTo U.toSubgroup).ρ) :
    ∃ m : (unitsModule Γ).V, ∀ u : U.toSubgroup, η.val u = (unitsModule Γ).ρ u m - m := by
  have : IsClosed (U.toSubgroup : Set Γ) := U.isClosed
  exact hilbert90_unitsRep (Γ := U.toSubgroup) (K := fixedFieldOf U.toSubgroup) (Ω := Ω)
    ⟨η.val, η.2⟩

/-- A class that vanishes on the kernel `U` of `χ` is a symbol `(χ, w)` with `w` in `Kˣ`. -/
lemma QZChar.exists_eq_cyclicClass_of_resH2_eq_zero (χ : ↥(QZChar Γ)) (x : (unitsModule Γ).H2)
    (hx : (unitsModule Γ).resH2 (OpenSubgroup.mk (ker χ) (isOpen_ker χ)) x = 0) :
    ∃ w : Kˣ, x = cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul w)) := by
  obtain ⟨s, hs⟩ := exists_eq_cyclicClass_of_resH2 (unitsModule Γ) χ
    (hilbert90_level (K := K) (OpenSubgroup.mk (ker χ) (isOpen_ker χ))) x hx
  obtain ⟨w, hw⟩ := (DiscreteUnits.ofBase_bijective (K := K) Γ).surjective s
  refine ⟨Additive.toMul w, ?_⟩
  rw [ofMul_toMul, hw]
  exact hs

include K in
/-- A symbol `(χ, w)` that vanishes makes `w` a norm from the kernel of `χ`. -/
lemma QZChar.exists_corestrictH0_eq_of_cyclicClass_eq_zero (χ : ↥(QZChar Γ))
    (w : (unitsModule Γ).H0) (hw : cyclicClass (unitsModule Γ).ρ χ w = 0) :
    ∃ y : ↥((unitsModule Γ).restrictTo (OpenSubgroup.mk (ker χ) (isOpen_ker χ))).H0,
      corestrictH0 (OpenSubgroup.mk (ker χ) (isOpen_ker χ)) y = w.val :=
  exists_corestrictH0_eq (unitsModule Γ) χ (OpenSubgroup.mk (ker χ) (isOpen_ker χ)) rfl
    (hilbert90_level (K := K) _) w hw

/-- The classes that die on `U = ker χ` are the symbols of `χ` with elements of `Kˣ`, and a
symbol `(χ, w)` vanishes exactly on the norms from `U`. -/
lemma QZChar.cyclicClass_spec (χ : ↥(QZChar Γ)) :
    let U := OpenSubgroup.mk (ker χ) (isOpen_ker χ)
    (∀ x : (unitsModule Γ).H2,
      (unitsModule Γ).resH2 U x = 0 ↔
        ∃ w : Kˣ, x = cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul w))) ∧
    ∀ w : (unitsModule Γ).H0,
      cyclicClass (unitsModule Γ).ρ χ w = 0 ↔
        ∃ y : ↥((unitsModule Γ).restrictTo U).H0, corestrictH0 U y = w.val := by
  intro U
  refine ⟨fun x ↦ ⟨exists_eq_cyclicClass_of_resH2_eq_zero χ x, ?_⟩,
    fun w ↦ ⟨exists_corestrictH0_eq_of_cyclicClass_eq_zero (K := K) χ w, ?_⟩⟩
  · rintro ⟨w, rfl⟩
    refine resH2_cyclicClass_eq_zero (k := 1) (one_smul ℕ _) fun u : U.toSubgroup ↦ ?_
    exact ⟨(DiscreteUnits.ofBase Γ Ω (Additive.ofMul w)).2 u, (one_smul ℕ (χ.val u)).trans u.2⟩
  · rintro ⟨y, hy⟩
    have h_zero : QZChar.comap (subgroupIncl U.toSubgroup) χ = 0 :=
      Subtype.ext (funext fun u : U.toSubgroup ↦ (QZChar.mem_ker_iff χ).mp u.2)
    rw [cyclicClass_corestrictH0 U χ y hy 0, smul_zero]
    rw [h_zero, map_zero, map_zero, AddMonoidHom.zero_apply]

variable [IsAlgClosed Ω] [Module.Finite K L] [Algebra.IsSeparable K L]

attribute [local instance low] Fintype.ofFinite in
/-- The norm from `U = Gal(Ω / L)` to `Γ` of a unit of `L` is its field norm: the cosets of `U`
are the `K`-embeddings of `L`. -/
lemma corestrictH0_ofBase_eq_norm (U : OpenSubgroup Γ) [IsProGalois U.toSubgroup L Ω] (y : Lˣ) :
    (unitsModule Γ).corestrictH0 U (DiscreteUnits.ofBase U.toSubgroup Ω (Additive.ofMul y)) =
      DiscreteUnits.ofBase Γ Ω (Additive.ofMul (y.map (Algebra.norm K))) := by
  have : IsGalois K Ω := (inferInstance : IsProGalois Γ K Ω).toIsGalois
  have h_fix : U.toSubgroup = fixingSubgroup Γ (Set.range (algebraMap L Ω)) :=
    (eq_fixingSubgroup_of_isProGalois (K := K) (L := L) (V := U.toSubgroup)).1
  have h_U (u : Γ) (hu : u ∈ U.toSubgroup) (l : L) : u • algebraMap L Ω l = algebraMap L Ω l :=
    (mem_fixingSubgroup_iff Γ).mp (h_fix ▸ hu) _ ⟨l, rfl⟩
  let res (q : Γ ⧸ U.toSubgroup) : L →ₐ[K] Ω :=
    (MulSemiringAction.toAlgHom K Ω q.out).comp (IsScalarTower.toAlgHom K L Ω)
  have res_inj : Injective res := by
    intro q q' h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    refine QuotientGroup.eq.mpr (h_fix.ge ((mem_fixingSubgroup_iff Γ).mpr ?_))
    rintro _ ⟨l, rfl⟩
    have h_l : q.out • algebraMap L Ω l = q'.out • algebraMap L Ω l := DFunLike.congr_fun h l
    rw [mul_smul, ← h_l, inv_smul_smul]
  have res_surj : Surjective res := by
    intro σ
    let τ : Ω →ₐ[K] Ω := σ.liftNormal Ω
    obtain ⟨g, hg⟩ := toAlgAut_surjective Γ (K := K) (Ω := Ω)
      (AlgEquiv.ofBijective τ (Algebra.IsAlgebraic.algHom_bijective τ))
    have hg_l (l : L) : g • algebraMap L Ω l = σ l := by
      have h1 : g • algebraMap L Ω l = τ (algebraMap L Ω l) := DFunLike.congr_fun hg _
      exact h1.trans (σ.liftNormal_commutes Ω l).symm
    refine ⟨(g : Γ ⧸ U.toSubgroup), AlgHom.ext fun l ↦ ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
    show (g : Γ ⧸ U.toSubgroup).out • algebraMap L Ω l = σ l
    rw [hu, mul_smul, h_U u u.2, hg_l]
  have h_sum : (unitsModule Γ).corestrictH0 U
        (DiscreteUnits.ofBase U.toSubgroup Ω (Additive.ofMul y)) =
      ∑ q : Γ ⧸ U.toSubgroup, unitsRep q.out
        ((DiscreteUnits.ofBase U.toSubgroup Ω (Additive.ofMul y)).1 : DiscreteUnits Ω) :=
    sum_funModule_apply U.toSubgroup _
  refine DiscreteUnits.ext ?_
  rw [h_sum, toMul_sum, Units.coe_prod]
  show ∏ q : Γ ⧸ U.toSubgroup, q.out • algebraMap L Ω (y : L) =
    algebraMap K Ω (Algebra.norm K (y : L))
  rw [Algebra.norm_eq_prod_embeddings K Ω]
  exact Equiv.prod_comp (Equiv.ofBijective res ⟨res_inj, res_surj⟩) fun σ ↦ σ (y : L)

/-- If the kernel of `χ` is the Galois group of `Ω / L`, then `(χ, x)` vanishes exactly when `x`
is a norm from `L`. -/
lemma cyclicClass_eq_zero_iff_norm {χ : QZChar Γ} [J : IsProGalois (ker χ) L Ω] (x : Kˣ) :
    cyclicClass unitsRep χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x)) = 0 ↔
      ∃ z : Lˣ, z.map (Algebra.norm K) = x := by
  let U : OpenSubgroup Γ := OpenSubgroup.mk (ker χ) (isOpen_ker χ)
  have : IsProGalois U.toSubgroup L Ω := J
  refine ((cyclicClass_spec χ).2 _).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := (DiscreteUnits.ofBase_bijective (K := L) (Ω := Ω) U.toSubgroup).surjective y
    have h_norm := (corestrictH0_ofBase_eq_norm (K := K) (L := L) U z.toMul).symm.trans
      ((congrArg (fun t ↦ (unitsModule Γ).corestrictH0 U t) hz).trans hy)
    have h := (DiscreteUnits.ofBase_bijective (K := K) (Ω := Ω) Γ).injective (Subtype.ext h_norm)
    exact ⟨z.toMul, Additive.ofMul.injective h⟩
  · rintro ⟨z, rfl⟩
    exact ⟨DiscreteUnits.ofBase U.toSubgroup Ω (Additive.ofMul z),
      corestrictH0_ofBase_eq_norm U z⟩

end New

end CyclicNorm

end
