import Lib.Adelic.Hecke.Basic
import Lib.Adelic.QuotientMeasure.Basic

/-!
# Class sums, orbit counting and means over compact subgroups

Model: a class sum over `Γ \ G / K` is a count of orbits with weight `1 / #stabiliser`. One counting
lemma (`New.sum_inv_eq_card_div_of_orbits`: the weights of the orbits of a finite group `S` on a
finite set `X` add up to `#X / #S`) gives both the change of level and the orbit unfolding. The
integral `New.classIntegral` over `Γ \ G` with `vol K = 1` is a normalised class sum. The mean of a
smooth representation over a compact group `H` is the average of `ρ g x` over the finitely many
cosets `g M` of a subgroup `M` fixing `x`: an averaging projection onto the `H`-fixed vectors.
-/

noncomputable section

/-! ## Counting orbits with weights -/

open Finset in
/-- Let the finite group `S` act on the finite set `X`, and let `φ : X → T` be onto, with fibres the
orbits. If `w (φ x)` is the order of the stabiliser of `x`, then `∑_{y ∈ T} 1 / w y = #X / #S`. -/
lemma New.sum_inv_eq_card_div_of_orbits {S X Y : Type*} [Group S] [Finite S] [Fintype X]
    [DecidableEq Y] [MulAction S X] (φ : X → Y) (T : Finset Y) (w : Y → ℕ)
    (h_maps : ∀ x, φ x ∈ T) (h_onto : ∀ y ∈ T, ∃ x, φ x = y)
    (h_orbit : ∀ x x', φ x' = φ x ↔ x' ∈ MulAction.orbit S x)
    (h_weight : ∀ x, w (φ x) = Nat.card (MulAction.stabilizer S x)) :
    ∑ y ∈ T, (w y : ℚ)⁻¹ = (Fintype.card X : ℚ) / Nat.card S := by
  classical
  have h_fibre : ∀ y ∈ T, (w y : ℚ)⁻¹ = (#{x | φ x = y} : ℚ) / Nat.card S := by
    intro y hy
    obtain ⟨x, rfl⟩ := h_onto y hy
    have h_card : #{x' | φ x' = φ x} = Nat.card (MulAction.orbit S x) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun x' ↦ h_orbit x x')
    have h_os : #{x' | φ x' = φ x} * w (φ x) = Nat.card S := by
      rw [h_card, h_weight, ← Nat.card_prod]
      exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup S x)
    have h_w : (w (φ x) : ℚ) ≠ 0 := by
      rw [h_weight]
      exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have h_S : (Nat.card S : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [inv_eq_one_div, div_eq_div_iff h_w h_S, one_mul]
    exact_mod_cast h_os.symm
  rw [sum_congr rfl h_fibre, ← sum_div, ← Nat.cast_sum,
    ← card_eq_sum_card_fiberwise (fun x _ ↦ h_maps x), card_univ]

section ClassMean

open DoubleCoset Finset Function MulAut Subgroup IsTopologicalGroup

namespace New

section Definitions

variable {G W W' : Type*} [Group G]

/-! ### Definitions -/

/-- The subgroup of k in G with f(gk) = f(g) for all g: the periods of f. -/
def rightStabilizer (f : G → W) : Subgroup G where
  carrier := {k : G | ∀ g : G, f (g * k) = f g}
  one_mem' := fun g ↦ congrArg f (mul_one g)
  mul_mem' := fun {a b} ha hb g ↦ (congrArg f (mul_assoc g a b).symm).trans ((hb _).trans (ha g))
  inv_mem' := fun {a} ha g ↦
    (ha (g * a⁻¹)).symm.trans (congrArg f (inv_mul_cancel_right g a))

@[simp] lemma mem_rightStabilizer {f : G → W} {k : G} :
    k ∈ rightStabilizer f ↔ ∀ g : G, f (g * k) = f g := .rfl

variable (Γ K K' : Subgroup G) [AddCommGroup W] [Module ℚ W] (f : G → W) [TopologicalSpace G]

/-- The class sum of `f` at the level `K ∩ Stab f`, divided by the index of that level in `K`: the
integral of `f` over `Γ \ G` with `vol K = 1`. -/
def classIntegral : W :=
  ((rightStabilizer f).relIndex K : ℚ)⁻¹ • classSum Γ (rightStabilizer f ⊓ K) f

/-- The pair `(Γ, K)` has finite type: `K` is compact and open, `Γ \ G / K` is finite and every
`Γ ∩ g K g⁻¹` is finite. -/
class HasFiniteType : Prop where
  /-- There are finitely many double cosets `Γ g K`. -/
  finite_classes : Finite (DoubleCoset.Quotient (Γ : Set G) K)
  /-- The stabiliser `Γ ∩ g K g⁻¹` of each point `g K` is finite. -/
  finite_aut (g : G) : Finite (classAut Γ K g)
  /-- `K` is open in `G`. -/
  isOpen : IsOpen (K : Set G)
  /-- `K` is compact. -/
  isCompact : IsCompact (K : Set G)

scoped[New.HasFiniteType] attribute [instance] HasFiniteType.finite_classes HasFiniteType.finite_aut
  Fintype.ofFinite

open HasFiniteType

/-! ### Smooth invariant functions, double cosets and their stabilisers -/

omit [TopologicalSpace G] in
/-- Every class in Γ\G/K' is the class of x q, with x the representative of a class in Γ\G/K and q
the representative of a coset in K/(K ∩ K'). -/
lemma surjective_doubleCoset_mk_mul :
    Surjective fun x : DoubleCosets Γ K × K ⧸ K'.subgroupOf K ↦
      DoubleCoset.mk Γ K' (x.1.out * x.2.out) := by
  intro p
  obtain ⟨c, hc⟩ : ∃ c, DoubleCoset.mk Γ K p.out = c := ⟨_, rfl⟩
  obtain ⟨γ, hγ, k, hk, h_dec⟩ :=
    DoubleCoset.eq.1 ((DoubleCoset.out_eq' c).trans hc.symm)
  obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (K'.subgroupOf K) ⟨k, hk⟩
  refine ⟨(c, ((⟨k, hk⟩ : K) : K ⧸ K'.subgroupOf K)), ?_⟩
  refine Eq.trans ?_ (DoubleCoset.out_eq' p)
  refine DoubleCoset.eq.2
    ⟨γ, hγ, ((l : K) : G)⁻¹, inv_mem (Subgroup.mem_subgroupOf.1 l.2), ?_⟩
  rw [hl, h_dec]
  simp [mul_assoc]

/-- The set of left Γ-invariant functions G → W whose stabiliser under right translation is open. -/
def smoothInvariants : Set (G → W) :=
  {f : G → W | Γ.FixesLeft f ∧ IsOpen (rightStabilizer f : Set G)}

open scoped Classical in
/-- Let `u` be an injection into `G` whose range contains `Γ`, and let `(Γ, K)` have finite type.
The `γ` with `u γ ∈ Γ` and `g⁻¹ (u γ) h ∈ K` form a finite set, with as many elements as
`Γ ∩ g K g⁻¹` if `g` and `h` lie in one class of `Γ \ G / K` and with none otherwise. -/
lemma exists_transporter {Δ : Type*} {u : Δ → G} (hu : Injective u)
    (hΓ : (Γ : Set G) ⊆ Set.range u) (K : Subgroup G) [HasFiniteType Γ K] (g h : G) :
    ∃ s : Finset Δ, (∀ γ : Δ, γ ∈ s ↔ u γ ∈ Γ ∧ g⁻¹ * u γ * h ∈ K) ∧
      #s = if DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K h then Nat.card (classAut Γ K g)
        else 0 := by
  let T : Set Δ := {γ | u γ ∈ Γ ∧ g⁻¹ * u γ * h ∈ K}
  by_cases h_class : DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K h
  swap
  · have h_empty (γ : Δ) : ¬(u γ ∈ Γ ∧ g⁻¹ * u γ * h ∈ K) := fun ⟨hγ, hK⟩ ↦
      h_class (DoubleCoset.eq.2
        ⟨(u γ)⁻¹, inv_mem hγ, g⁻¹ * u γ * h, hK, by group⟩)
    exact ⟨∅, fun γ ↦ by simp [h_empty γ], by rw [ite_eq_right h_class, card_empty]⟩
  obtain ⟨a, ha, k, hk, rfl⟩ := DoubleCoset.eq.1 h_class
  -- `γ ↦ u γ * a` is a bijection from the set onto the stabiliser of `g K`
  have h_iff (x : G) : x * a ∈ classAut Γ K g ↔ x ∈ Γ ∧ g⁻¹ * x * (a * g * k) ∈ K := by
    have h_word : g⁻¹ * x * (a * g * k) = g⁻¹ * (x * a) * g * k := by group
    rw [mem_classAut, Γ.mul_mem_cancel_right ha, h_word, K.mul_mem_cancel_right hk]
  let θ (γ : T) : classAut Γ K g := ⟨u γ.1 * a, (h_iff _).2 γ.2⟩
  have h_inj : Injective θ := fun x y hxy ↦
    Subtype.ext (hu (mul_right_cancel (congrArg Subtype.val hxy)))
  have h_surj : Surjective θ := fun t ↦ by
    have h_t : (t : G) * a⁻¹ ∈ Γ :=
      mul_mem (mem_classAut.1 t.2).1 (inv_mem ha)
    obtain ⟨γ, hγ⟩ := hΓ h_t
    have h_back : u γ * a = t := by rw [hγ, inv_mul_cancel_right]
    exact ⟨⟨γ, (h_iff _).1 (by rw [h_back]; exact t.2)⟩, Subtype.ext h_back⟩
  have : Finite (classAut Γ K g) := HasFiniteType.finite_aut g
  have h_finite : T.Finite := Set.finite_coe_iff.1 (Finite.of_injective θ h_inj)
  refine ⟨h_finite.toFinset, fun γ ↦ h_finite.mem_toFinset, ?_⟩
  rw [ite_eq_left h_class, ← Nat.card_eq_card_finite_toFinset h_finite]
  exact Nat.card_eq_of_bijective θ ⟨h_inj, h_surj⟩

end Definitions

open HasFiniteType

variable {G W W' : Type*} [Group G] {Γ K K' L : Subgroup G} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] {f : G → W}

/-- The order of the stabiliser `classAut Γ K g` depends only on the class ΓgK. -/
lemma card_classAut_out (g : G) :
    Nat.card (classAut Γ K g) = Nat.card (classAut Γ K (DoubleCoset.mk Γ K g).out) := by
  obtain ⟨γ, hγ, k, hk, h_out⟩ := DoubleCoset.mk_out_eq_mul Γ K g
  rw [h_out, card_classAut_mul_mul hγ hk]

/-- The integral over `Γ \ G` of a complex function commutes with multiplication by a constant. -/
@[simp] lemma classIntegral_const_mul (β : ℂ) (f : G → ℂ) :
    classIntegral Γ K (fun g : G ↦ β * f g) = β * classIntegral Γ K f := by
  by_cases hβ : β = 0
  · simp [hβ, classIntegral, classSum]
  have h_periods : rightStabilizer (fun g ↦ β * f g) = rightStabilizer f := by
    ext k
    exact forall_congr' fun g ↦ mul_right_inj' hβ
  simp only [classIntegral]
  rw [h_periods]
  simp only [classSum, mul_finsum, mul_smul_comm]

/-- If `K` fixes `f` under right translation, the integral is the class sum. -/
lemma classIntegral_eq_classSum (hK : K ≤ rightStabilizer f) :
    classIntegral Γ K f = classSum Γ K f := by
  rw [classIntegral, relIndex_eq_one.2 hK, inf_eq_right.2 hK, Nat.cast_one, inv_one, one_smul]

omit [AddCommGroup W] [Module ℚ W] in
/-- A left `Γ`-invariant and right `K`-invariant `f` takes the same value at `g` and at the chosen
representative of the double coset `Γ g K`. -/
lemma apply_doubleCoset_out (hl : Γ.FixesLeft f) (hK : K ≤ rightStabilizer f) (g : G) :
    f (DoubleCoset.mk Γ K g).out = f g := by
  obtain ⟨γ, hγ, k, hk, h_out⟩ := DoubleCoset.mk_out_eq_mul Γ K g
  rw [h_out, mem_rightStabilizer.1 (hK hk), hl γ hγ]

/-- Passing through the representative at a smaller level does not change the class. -/
lemma mk_out_of_le (h_le : L ≤ K) (g : G) :
    DoubleCoset.mk Γ K (DoubleCoset.mk Γ L g).out = DoubleCoset.mk Γ K g := by
  obtain ⟨γ, hγ, l, hl, h_out⟩ := DoubleCoset.mk_out_eq_mul Γ L g
  rw [h_out]
  exact DoubleCoset.eq.2 ⟨γ⁻¹, inv_mem hγ, l⁻¹, inv_mem (h_le hl), by group⟩

/-- Change of variables `x = g a` in a class sum, where `a⁻¹ K' a = L`. -/
lemma classSum_comp_mul_right (a : G) (h_mem : ∀ x : G, x ∈ L ↔ a * x * a⁻¹ ∈ K')
    (ψ : DoubleCoset.Quotient (Γ : Set G) L → W) :
    classSum Γ K' (fun g ↦ ψ (DoubleCoset.mk Γ L (g * a))) =
      classSum Γ L (fun x ↦ ψ (DoubleCoset.mk Γ L x)) := by
  -- right multiplication by `a` matches the classes of the two levels
  let e : DoubleCoset.Quotient (Γ : Set G) K' ≃ DoubleCoset.Quotient (Γ : Set G) L :=
    { toFun := fun c ↦ DoubleCoset.mk Γ L (c.out * a)
      invFun := fun d ↦ DoubleCoset.mk Γ K' (d.out * a⁻¹)
      left_inv := fun c ↦ by
        obtain ⟨γ, hγ, l, hl, h_out⟩ := DoubleCoset.mk_out_eq_mul Γ L (c.out * a)
        refine Eq.trans ?_ (DoubleCoset.out_eq' c)
        change DoubleCoset.mk Γ K' ((DoubleCoset.mk Γ L (c.out * a)).out * a⁻¹) = _
        rw [h_out]
        exact DoubleCoset.eq.2
          ⟨γ⁻¹, inv_mem hγ, (a * l * a⁻¹)⁻¹, inv_mem ((h_mem l).1 hl), by group⟩
      right_inv := fun d ↦ by
        obtain ⟨γ, hγ, k, hk, h_out⟩ := DoubleCoset.mk_out_eq_mul Γ K' (d.out * a⁻¹)
        refine Eq.trans ?_ (DoubleCoset.out_eq' d)
        change DoubleCoset.mk Γ L ((DoubleCoset.mk Γ K' (d.out * a⁻¹)).out * a) = _
        rw [h_out]
        have h_back : a⁻¹ * k * a ∈ L := (h_mem _).2 (by
          have h_word : a * (a⁻¹ * k * a) * a⁻¹ = k := by group
          rw [h_word]; exact hk)
        exact DoubleCoset.eq.2 ⟨γ⁻¹, inv_mem hγ, (a⁻¹ * k * a)⁻¹, inv_mem h_back, by group⟩ }
  unfold classSum
  conv_rhs => rw [← finsum_comp_equiv e]
  refine finsum_congr fun c ↦ ?_
  have h_aut : classAut Γ K' c.out = classAut Γ L (c.out * a) := by
    ext s
    have h_word : a * ((c.out * a)⁻¹ * s * (c.out * a)) * a⁻¹ = c.out⁻¹ * s * c.out := by group
    rw [mem_classAut, mem_classAut, h_mem, h_word]
  have h_e : DoubleCoset.mk Γ L (e c).out = e c := DoubleCoset.out_eq' _
  beta_reduce
  rw [h_e]
  change _ = (Nat.card (classAut Γ L (DoubleCoset.mk Γ L (c.out * a)).out) : ℚ)⁻¹ •
    ψ (DoubleCoset.mk Γ L (c.out * a))
  rw [← card_classAut_out, h_aut]

/-! ### Finite sums over the classes -/

variable [TopologicalSpace G]

/-- For finitely many classes the class sum is a finite sum. -/
lemma classSum_eq_sum [HasFiniteType Γ K] (f : G → W) :
    classSum Γ K f = ∑ c : DoubleCoset.Quotient (Γ : Set G) K,
      (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ • f c.out :=
  finsum_eq_sum_of_fintype _

/-- If `(Γ, K)` has finite type, then so has `(Γ, K')` for every open subgroup `K'` of `K`. -/
lemma HasFiniteType.of_le [H : HasFiniteType Γ K] [IsTopologicalGroup G] (h_le : K' ≤ K)
    (h_open : IsOpen (K' : Set G)) : HasFiniteType Γ K' := by
  refine ⟨?_, fun g ↦ ?_, h_open,
    H.isCompact.of_isClosed_subset (K'.isClosed_of_isOpen h_open) h_le⟩
  · have : Finite (K ⧸ K'.subgroupOf K) :=
      Nat.finite_of_card_ne_zero (H.isCompact.relIndex_ne_zero h_open)
    have := H.finite_classes
    exact Finite.of_surjective _ (surjective_doubleCoset_mk_mul Γ K K')
  · have := H.finite_aut g
    have h_aut : classAut Γ K' g ≤ classAut Γ K g := inf_le_inf_left Γ (comap_mono h_le)
    exact Finite.of_injective _ (Subgroup.inclusion_injective h_aut)

/-- If all stabilisers are trivial, the class sum of `1` counts the classes. -/
lemma card_classes_eq_classSum [HasFiniteType Γ K] (h_free : ∀ g : G, classAut Γ K g = ⊥) :
    (Nat.card (DoubleCosets Γ K) : ℝ) = classSum Γ K 1 := by
  simp [classSum_eq_sum, h_free]

open scoped Pointwise in
/-- If all stabilisers are trivial and `K` fixes `f`, the integral of `f` is a sum of values of `f`,
one for each class. -/
lemma classIntegral_mem_nsmul [HasFiniteType Γ K] (h_free : ∀ g : G, classAut Γ K g = ⊥)
    (hK : K ≤ rightStabilizer f) {A : Set W} (hA : ∀ g : G, f g ∈ A) :
    classIntegral Γ K f ∈ Nat.card (DoubleCosets Γ K) • A := by
  have h_int : classIntegral Γ K f = ∑ c : DoubleCosets Γ K, f c.out := by
    rw [classIntegral_eq_classSum hK, classSum_eq_sum]
    exact sum_congr rfl fun c _ ↦ by
      rw [h_free, card_bot, Nat.cast_one, inv_one, one_smul]
  have h_card : Nat.card (DoubleCosets Γ K) • A = ∑ _c : DoubleCosets Γ K, A := by
    rw [sum_const, card_univ, Nat.card_eq_fintype_card]
  rw [h_int, h_card]
  exact Set.finsetSum_mem_finsetSum univ _ _ fun c _ ↦ hA _

/-- The class sum of a nonnegative function that is positive at some class representative is
positive. -/
lemma classSum_pos [HasFiniteType Γ K] [PartialOrder W] [IsOrderedAddMonoid W]
    [PosSMulStrictMono ℚ W] (h_nonneg : ∀ g : G, 0 ≤ f g) {c : DoubleCosets Γ K}
    (hc : 0 < f c.out) : 0 < classSum Γ K f := by
  have h_w (d : DoubleCosets Γ K) : (0 : ℚ) < (Nat.card (classAut Γ K d.out) : ℚ)⁻¹ := by
    have : (0 : ℚ) < Nat.card (classAut Γ K d.out) := Nat.cast_pos.2 Nat.card_pos
    positivity
  rw [classSum_eq_sum]
  exact sum_pos' (fun d _ ↦ smul_nonneg (h_w d).le (h_nonneg _))
    ⟨c, mem_univ c, smul_pos (h_w c) hc⟩

lemma classSum_one_pos [HasFiniteType Γ K] : (0 : ℝ) < classSum Γ K 1 :=
  classSum_pos (fun _ ↦ zero_le_one) (c := DoubleCoset.mk Γ K 1) zero_lt_one

/-- Additive maps commute with class sums. -/
lemma map_classSum [HasFiniteType Γ K] {F : Type*} [FunLike F W W'] [AddMonoidHomClass F W W']
    (L : F) (f : G → W) : L (classSum Γ K f) = classSum Γ K fun g : G ↦ L (f g) := by
  rw [classSum_eq_sum, classSum_eq_sum, map_sum]
  exact sum_congr rfl fun c _ ↦ map_rat_smul L _ _

/-- The class sum commutes with finite sums of functions. -/
lemma classSum_sum [HasFiniteType Γ K] {ι : Type*} (s : Finset ι) (f : ι → G → W) :
    classSum Γ K (fun g : G ↦ ∑ i ∈ s, f i g) = ∑ i ∈ s, classSum Γ K (f i) := by
  simp only [classSum_eq_sum, smul_sum]
  exact sum_comm

variable [IsTopologicalGroup G]

/-! ### Change of level -/

/-- For `k ∈ K`, exactly one coset `q` in `K / (L ∩ K)` has `q.out⁻¹ * k ∈ L`. -/
lemma card_filter_out_inv_mul_mem_eq_one {G : Type*} [Group G] (K L : Subgroup G)
    [Fintype (K ⧸ L.subgroupOf K)] [DecidablePred (· ∈ L)] (k : K) :
    #{q : K ⧸ L.subgroupOf K | (q.out⁻¹ * k : G) ∈ L} = 1 := by
  refine card_eq_one.2 ⟨(k : K ⧸ L.subgroupOf K), ?_⟩
  ext q
  have h_eq := QuotientGroup.eq (s := L.subgroupOf K) (a := q.out) (b := k)
  rw [QuotientGroup.out_eq', Subgroup.mem_subgroupOf] at h_eq
  rw [mem_filter, mem_singleton, and_iff_right (mem_univ q)]
  exact h_eq.symm

/-- Mass formula over one class: the weights of the classes of level `L` above the class `c` of
level `K` add up to `[K : L]` times the weight of `c`. -/
lemma sum_inv_card_classAut_fibre [H : HasFiniteType Γ K] [J : HasFiniteType Γ L] (h_le : L ≤ K)
    [DecidableEq (DoubleCoset.Quotient (Γ : Set G) K)]
    (c : DoubleCoset.Quotient (Γ : Set G) K) :
    ∑ d ∈ univ.filter (fun d : DoubleCoset.Quotient (Γ : Set G) L ↦
        DoubleCoset.mk Γ K d.out = c), (Nat.card (classAut Γ L d.out) : ℚ)⁻¹ =
      (L.relIndex K : ℚ) * (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : G, c.out = g := ⟨_, rfl⟩
  have h_cg : DoubleCoset.mk Γ K g = c := by rw [← hg]; exact DoubleCoset.out_eq' c
  rw [hg]
  have : Finite (K ⧸ L.subgroupOf K) :=
    Nat.finite_of_card_ne_zero (H.isCompact.relIndex_ne_zero J.isOpen)
  have : Fintype (K ⧸ L.subgroupOf K) := Fintype.ofFinite _
  have : Finite (classAut Γ K g) := H.finite_aut g
  -- the stabiliser of `g K` acts on the cosets `K / L` by `s ↦ g⁻¹ s g`
  let θ : classAut Γ K g →* K :=
    { toFun := fun s ↦ ⟨g⁻¹ * (s : G) * g, (mem_classAut.1 s.2).2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
  let : MulAction (classAut Γ K g) (K ⧸ L.subgroupOf K) := MulAction.compHom _ θ
  let ψ (q : K ⧸ L.subgroupOf K) : DoubleCoset.Quotient (Γ : Set G) L :=
    DoubleCoset.mk Γ L (g * (q.out : G))
  have h_smul (s : classAut Γ K g) (q : K ⧸ L.subgroupOf K) :
      s • q = ((θ s * q.out : K) : K ⧸ L.subgroupOf K) := by
    rw [← smul_eq_mul, MulAction.Quotient.mk_smul_out]
    rfl
  have h_iff (s : classAut Γ K g) (q q' : K ⧸ L.subgroupOf K) :
      s • q = q' ↔ (g * (q.out : G))⁻¹ * (s : G)⁻¹ * (g * (q'.out : G)) ∈ L := by
    have h_eq := QuotientGroup.eq (s := L.subgroupOf K) (a := θ s * q.out) (b := q'.out)
    rw [QuotientGroup.out_eq', Subgroup.mem_subgroupOf] at h_eq
    have h_coe : (((θ s * q.out)⁻¹ * q'.out : K) : G) =
        (g * (q.out : G))⁻¹ * (s : G)⁻¹ * (g * (q'.out : G)) := by
      change (g⁻¹ * (s : G) * g * (q.out : G))⁻¹ * (q'.out : G) = _
      group
    rw [h_smul, h_eq, h_coe]
  have h_orbit (q q' : K ⧸ L.subgroupOf K) :
      ψ q' = ψ q ↔ q' ∈ MulAction.orbit (classAut Γ K g) q := by
    rw [eq_comm]
    refine DoubleCoset.eq.trans ⟨?_, ?_⟩
    · rintro ⟨γ, hγ, l, hl, h_eq⟩
      have h_γ : g⁻¹ * γ * g = (q'.out : G) * l⁻¹ * (q.out : G)⁻¹ := by
        have h_q' : (q'.out : G) = g⁻¹ * (γ * (g * (q.out : G)) * l) := by
          rw [← h_eq, inv_mul_cancel_left]
        rw [h_q']
        group
      have h_mem : γ ∈ classAut Γ K g := mem_classAut.2 ⟨hγ, by
        rw [h_γ]
        exact mul_mem (mul_mem q'.out.2 (inv_mem (h_le hl))) (inv_mem q.out.2)⟩
      refine ⟨⟨γ, h_mem⟩, (h_iff _ _ _).2 ?_⟩
      have h_l : (g * (q.out : G))⁻¹ * γ⁻¹ * (g * (q'.out : G)) = l := by
        rw [h_eq]
        group
      change (g * (q.out : G))⁻¹ * γ⁻¹ * (g * (q'.out : G)) ∈ L
      rw [h_l]
      exact hl
    · rintro ⟨s, hs⟩
      exact ⟨s, (mem_classAut.1 s.2).1, _, (h_iff _ _ _).1 hs, by group⟩
  have h_stab (q : K ⧸ L.subgroupOf K) :
      Nat.card (classAut Γ L (ψ q).out) =
        Nat.card (MulAction.stabilizer (classAut Γ K g) q) := by
    have h_rep : Nat.card (classAut Γ L (ψ q).out) =
        Nat.card (classAut Γ L (g * (q.out : G))) := (card_classAut_out _).symm
    have h_mem (s : classAut Γ K g) : s ∈ MulAction.stabilizer (classAut Γ K g) q ↔
        (s : G) ∈ classAut Γ L (g * (q.out : G)) := by
      have h_inv : ((g * (q.out : G))⁻¹ * (s : G)⁻¹ * (g * (q.out : G)))⁻¹ =
          (g * (q.out : G))⁻¹ * (s : G) * (g * (q.out : G)) := by group
      rw [MulAction.mem_stabilizer_iff, h_iff, mem_classAut,
        and_iff_right (mem_classAut.1 s.2).1, ← inv_mem_iff, h_inv]
    have h_sub (t : G) (ht : t ∈ classAut Γ L (g * (q.out : G))) : t ∈ classAut Γ K g := by
      obtain ⟨h_Γ, h_L⟩ := mem_classAut.1 ht
      have h_word : g⁻¹ * t * g =
          (q.out : G) * ((g * (q.out : G))⁻¹ * t * (g * (q.out : G))) * (q.out : G)⁻¹ := by group
      refine mem_classAut.2 ⟨h_Γ, ?_⟩
      rw [h_word]
      exact mul_mem (mul_mem q.out.2 (h_le h_L)) (inv_mem q.out.2)
    rw [h_rep]
    exact Nat.card_congr
      { toFun := fun t ↦ ⟨⟨t.1, h_sub _ t.2⟩, (h_mem _).2 t.2⟩
        invFun := fun s ↦ ⟨s.1.1, (h_mem s.1).1 s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have h_maps (q : K ⧸ L.subgroupOf K) : ψ q ∈ univ.filter (fun d ↦
      DoubleCoset.mk Γ K d.out = c) := by
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [mk_out_of_le h_le, ← h_cg]
    exact DoubleCoset.mk_mul_mem q.out g
  have h_onto : ∀ d ∈ univ.filter (fun d : DoubleCoset.Quotient (Γ : Set G) L ↦
      DoubleCoset.mk Γ K d.out = c), ∃ q, ψ q = d := by
    intro d hd
    obtain ⟨γ, hγ, k, hk, h_dec⟩ := DoubleCoset.eq.1 (h_cg.trans (mem_filter.1 hd).2.symm)
    obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (L.subgroupOf K) ⟨k, hk⟩
    refine ⟨((⟨k, hk⟩ : K) : K ⧸ L.subgroupOf K), ?_⟩
    refine Eq.trans ?_ (DoubleCoset.out_eq' d)
    refine DoubleCoset.eq.2
      ⟨γ, hγ, ((l : K) : G)⁻¹, inv_mem (Subgroup.mem_subgroupOf.1 l.2), ?_⟩
    rw [hl, h_dec]
    simp [mul_assoc]
  have h_index : L.relIndex K = Fintype.card (K ⧸ L.subgroupOf K) := Nat.card_eq_fintype_card
  rw [sum_inv_eq_card_div_of_orbits ψ _ (fun d ↦ Nat.card (classAut Γ L d.out)) h_maps h_onto
    h_orbit h_stab, h_index, div_eq_mul_inv]

/-- Change of level for a function of the class at level `K`. -/
lemma classSum_mk_eq_relIndex_smul [HasFiniteType Γ K] [HasFiniteType Γ L] (h_le : L ≤ K)
    (φ : DoubleCoset.Quotient (Γ : Set G) K → W) :
    classSum Γ L (fun x ↦ φ (DoubleCoset.mk Γ K x)) =
      (L.relIndex K : ℚ) • classSum Γ K (fun x ↦ φ (DoubleCoset.mk Γ K x)) := by
  classical
  rw [classSum_eq_sum, classSum_eq_sum,
    ← sum_fiberwise univ (fun d : DoubleCoset.Quotient (Γ : Set G) L ↦
      DoubleCoset.mk Γ K d.out), smul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [DoubleCoset.out_eq' c, smul_smul, ← sum_inv_card_classAut_fibre h_le c, sum_smul]
  exact sum_congr rfl fun d hd ↦ by rw [(mem_filter.1 hd).2]

/-- Change of level and of variable in a class sum. Let `L = a⁻¹ K' a ≤ K`, and let `F g` be the
value of `f` at the representative of the class `Γ (g a) K`. Then the class sum of `F` over
`Γ \ G / K'` is `[K : L]` times the class sum of `f` over `Γ \ G / K`. -/
lemma classSum_eq_relIndex_smul [H : HasFiniteType Γ K] [J : HasFiniteType Γ K']
    {L : Subgroup G} {F : G → W} (hLK : L ≤ K) (a : G) (hL : K'.comap (conj a) = L)
    (hfF : ∀ g : G, f (DoubleCoset.mk Γ K (g * a)).out = F g) :
    classSum Γ K' F = (L.relIndex K : ℚ) • classSum Γ K f := by
  have h_mem (x : G) : x ∈ L ↔ a * x * a⁻¹ ∈ K' := by
    rw [← hL]
    rfl
  have hL_open : IsOpen (L : Set G) := by
    rw [← hL]
    exact J.isOpen.preimage (continuous_conj a)
  have : HasFiniteType Γ L := H.of_le hLK hL_open
  let φ (c : DoubleCoset.Quotient (Γ : Set G) K) : W := f c.out
  have hF : F = fun g ↦ φ (DoubleCoset.mk Γ K (DoubleCoset.mk Γ L (g * a)).out) :=
    funext fun g ↦ by rw [mk_out_of_le hLK]; exact (hfF g).symm
  have hf : classSum Γ K f = classSum Γ K fun x ↦ φ (DoubleCoset.mk Γ K x) := by
    refine finsum_congr fun c ↦ ?_
    have h_c : φ (DoubleCoset.mk Γ K c.out) = f c.out := by rw [DoubleCoset.out_eq' c]
    beta_reduce
    rw [h_c]
  have h_red : (fun x ↦ φ (DoubleCoset.mk Γ K (DoubleCoset.mk Γ L x).out)) =
      fun x ↦ φ (DoubleCoset.mk Γ K x) := funext fun x ↦ by rw [mk_out_of_le hLK]
  rw [hF, classSum_comp_mul_right a h_mem (fun d ↦ φ (DoubleCoset.mk Γ K d.out)), h_red, hf]
  exact classSum_mk_eq_relIndex_smul hLK φ

/-- For `K' ≤ K` the class sum of `1` at level `K'` is `[K : K']` times that at level `K`. -/
lemma classSum_one_of_le [HasFiniteType Γ K] [HasFiniteType Γ K'] (h_le : K' ≤ K) :
    classSum Γ K' 1 = (K'.relIndex K : ℝ) * classSum Γ K 1 := by
  refine (classSum_mk_eq_relIndex_smul h_le fun _ ↦ (1 : ℝ)).trans ?_
  rw [Rat.smul_def, Rat.cast_natCast]
  rfl

/-- For left `Γ`-invariant `f` the integral is `[K : K']⁻¹` times the class sum for `K'` of
`g ↦ f (g * a)`, whenever `K' ≤ K` and `a⁻¹ K' a` lies in both `K` and the periods of `f`. -/
lemma classIntegral_eq_classSum_mul [H : HasFiniteType Γ K] [J : HasFiniteType Γ K']
    (hl : Γ.FixesLeft f) (a : G) (h_le : K'.comap (conj a) ≤ rightStabilizer f ⊓ K) (hK' : K' ≤ K) :
    classIntegral Γ K f = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' fun g : G ↦ f (g * a) := by
  obtain ⟨S, hS⟩ : ∃ S : Subgroup G, rightStabilizer f ⊓ K = S := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Subgroup G, K'.comap (conj a) = L := ⟨_, rfl⟩
  rw [hL, hS] at h_le
  have h_mem (x : G) : x ∈ L ↔ a * x * a⁻¹ ∈ K' := by
    rw [← hL]
    rfl
  have hL_open : IsOpen (L : Set G) := by
    rw [← hL]
    exact J.isOpen.preimage (continuous_conj a)
  have h_SK : S ≤ K := hS ▸ inf_le_right
  have h_Sf : S ≤ rightStabilizer f := hS ▸ inf_le_left
  have HS : HasFiniteType Γ S := H.of_le h_SK (isOpen_mono h_le hL_open)
  have : HasFiniteType Γ L := H.of_le (h_le.trans h_SK) hL_open
  have h_sum : classSum Γ K' (fun g ↦ f (g * a)) = (L.relIndex S : ℚ) • classSum Γ S f :=
    classSum_eq_relIndex_smul h_le a hL fun g ↦ apply_doubleCoset_out hl h_Sf _
  -- conjugation preserves volume: the two levels `K'` and `L` have the same index in `K`
  have h_conj : K'.relIndex K = L.relIndex K := by
    have h_same : classSum Γ K' (1 : G → ℝ) = classSum Γ L 1 :=
      classSum_comp_mul_right a h_mem fun _ ↦ (1 : ℝ)
    rw [classSum_one_of_le hK', classSum_one_of_le (h_le.trans h_SK)] at h_same
    exact_mod_cast mul_right_cancel₀ classSum_one_pos.ne' h_same
  have h_index : K'.relIndex K = L.relIndex S * S.relIndex K := by
    rw [h_conj, relIndex_mul_relIndex L S K h_le h_SK]
  have h_ne : (L.relIndex S : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (HS.isCompact.relIndex_ne_zero hL_open)
  have h_int : classIntegral Γ K f = (S.relIndex K : ℚ)⁻¹ • classSum Γ S f := by
    rw [classIntegral, ← hS, inf_relIndex_right]
  rw [h_int, h_sum, h_index, Nat.cast_mul, mul_inv_rev, mul_smul, inv_smul_smul₀ h_ne]

/-- For left `Γ`-invariant `f`, the integral is `[K : K']⁻¹` times the class sum at a level
`K' ≤ K` that fixes `f`. -/
lemma classIntegral_eq_inv_smul_classSum [HasFiniteType Γ K] [HasFiniteType Γ K']
    (hl : Γ.FixesLeft f) (h_fix : K' ≤ rightStabilizer f) (hK' : K' ≤ K) :
    classIntegral Γ K f = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' f := by
  have h_le : K'.comap (conj (1 : G)) ≤ rightStabilizer f ⊓ K := fun k hk ↦ by
    have h_k : k ∈ K' := by simpa using hk
    exact ⟨h_fix h_k, hK' h_k⟩
  simpa only [mul_one] using classIntegral_eq_classSum_mul hl 1 h_le hK'

/-! ### Additivity and translation invariance -/

/-- Let the `f i` be smooth and left `Γ`-invariant, `φ i` additive maps and
`F g = ∑ i ∈ s, φ i (f i (g * a i))`. Then the integral of `F` is the sum of the `φ i` of the
integrals of the `f i`. -/
lemma classIntegral_sum [H : HasFiniteType Γ K] {ι : Type*} {F : G → W'} (s : Finset ι)
    (φ : ι → W →+ W') (a : ι → G) {f : ι → G → W} (hf : ∀ i : ι, f i ∈ smoothInvariants Γ)
    (hF : ∀ g : G, F g = ∑ i ∈ s, φ i (f i (g * a i))) :
    classIntegral Γ K F = ∑ i ∈ s, φ i (classIntegral Γ K (f i)) := by
  -- one level `M` that serves all the terms
  obtain ⟨N, hN⟩ : ∃ N : ι → Subgroup G,
      ∀ i, N i = (rightStabilizer (f i) ⊓ K).comap (conj (a i)⁻¹) := ⟨_, fun _ ↦ rfl⟩
  have hN_open (i : ι) : IsOpen (N i : Set G) := by
    rw [hN]
    exact ((hf i).2.inter H.isOpen).preimage (continuous_conj _)
  have h_inf : IsOpen ((s.inf N : Subgroup G) : Set G) :=
    Finset.inf_induction (p := fun U : Subgroup G ↦ IsOpen (U : Set G)) isOpen_univ
      (fun _ hU _ hV ↦ hU.inter hV) fun i _ ↦ hN_open i
  obtain ⟨M, hM⟩ : ∃ M : Subgroup G, K ⊓ s.inf N = M := ⟨_, rfl⟩
  have hM_K : M ≤ K := hM ▸ inf_le_left
  have hM_open : IsOpen (M : Set G) := by
    rw [← hM]
    exact H.isOpen.inter h_inf
  have : HasFiniteType Γ M := H.of_le hM_K hM_open
  have h_conj (i : ι) (hi : i ∈ s) : M.comap (conj (a i)) ≤ rightStabilizer (f i) ⊓ K := by
    intro k hk
    have h_N : conj (a i) k ∈ N i := (Finset.inf_le hi : s.inf N ≤ N i) (hM.ge.trans inf_le_right hk)
    rw [hN] at h_N
    simpa [mul_assoc] using h_N
  have hF_left : Γ.FixesLeft F := fun γ hγ g ↦ by
    rw [hF, hF]
    exact sum_congr rfl fun i _ ↦ by rw [mul_assoc, (hf i).1 γ hγ]
  have hF_right : M ≤ rightStabilizer F := fun k hk g ↦ by
    rw [hF, hF]
    refine sum_congr rfl fun i hi ↦ congrArg (φ i) ?_
    have h_k : (a i)⁻¹ * k * a i ∈ M.comap (conj (a i)) := by
      change a i * ((a i)⁻¹ * k * a i) * (a i)⁻¹ ∈ M
      have h_word : a i * ((a i)⁻¹ * k * a i) * (a i)⁻¹ = k := by group
      rw [h_word]
      exact hk
    have h_word : g * k * a i = g * a i * ((a i)⁻¹ * k * a i) := by group
    rw [h_word]
    exact (h_conj i hi h_k).1 _
  rw [classIntegral_eq_inv_smul_classSum hF_left hF_right hM_K, funext hF, classSum_sum, smul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [classIntegral_eq_classSum_mul (hf i).1 (a i) (h_conj i hi) hM_K, map_rat_smul, map_classSum]

end New

end ClassMean

/-! ## Linearity of the integral over `Γ \ G`, and smooth functions -/

section Linearity

open Finset MulAut Subgroup IsTopologicalGroup

namespace New

variable {G W W' : Type*} [Group G] {Γ K : Subgroup G} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] {f : G → W} [TopologicalSpace G] [IsTopologicalGroup G]

/-- The integral over `Γ \ G` is additive on `smoothInvariants Γ`. -/
lemma classIntegral_add [HasFiniteType Γ K] {g : G → W} (hf : f ∈ smoothInvariants Γ)
    (hg : g ∈ smoothInvariants Γ) :
    classIntegral Γ K (f + g) = classIntegral Γ K f + classIntegral Γ K g := by
  have h := classIntegral_sum (K := K) (F := f + g) (univ : Finset Bool)
    (fun _ ↦ AddMonoidHom.id W) (fun _ ↦ 1) (f := fun b ↦ cond b f g)
    (Bool.forall_bool.2 ⟨hg, hf⟩) (fun x ↦ by simp)
  simpa using h

/-- The integral commutes with additive maps of the values and does not change under right
translation. -/
lemma classIntegral_map_mul_right [HasFiniteType Γ K] (L : W →+ W') {F : G → W'} (a : G)
    (hf : f ∈ smoothInvariants Γ) (hF : ∀ g : G, F g = L (f (g * a))) :
    classIntegral Γ K F = L (classIntegral Γ K f) := by
  have h := classIntegral_sum (K := K) (F := F) (univ : Finset Unit) (fun _ ↦ L) (fun _ ↦ a)
    (f := fun _ ↦ f) (fun _ ↦ hf) (fun x ↦ by simp [hF])
  simpa using h

variable (R : Type*) [CommSemiring R] [Module R W]

/-- The smooth functions `G → W`, those fixed under right translation by an open subgroup, as a
subrepresentation of the right regular representation. -/
def smoothFunctions : Subrepresentation (rightRegular R G W) where
  toSubmodule :=
    { carrier := {f : G → W | IsOpen (rightStabilizer f : Set G)}
      zero_mem' := by
        have h_top : rightStabilizer (0 : G → W) = ⊤ := eq_top_iff.2 fun _ _ _ ↦ rfl
        change IsOpen (rightStabilizer (0 : G → W) : Set G)
        rw [h_top]
        exact isOpen_univ
      add_mem' := fun {f g} hf hg ↦
        isOpen_mono (H₁ := rightStabilizer f ⊓ rightStabilizer g)
          (fun k hk x ↦ by simp only [Pi.add_apply, hk.1 x, hk.2 x]) (hf.inter hg)
      smul_mem' := fun c f hf ↦
        isOpen_mono (H₁ := rightStabilizer f) (fun k hk x ↦ by simp only [Pi.smul_apply, hk x]) hf }
  apply_mem_toSubmodule a f hf := by
    -- the translate of `f` by `a` is fixed by `a * rightStabilizer f * a⁻¹`
    refine isOpen_mono (H₁ := (rightStabilizer f).comap (conj a⁻¹).toMonoidHom) (fun k hk g ↦ ?_)
      (hf.preimage (continuous_conj _))
    have h_word : g * k * a = g * a * (a⁻¹ * k * a⁻¹⁻¹) := by group
    change f (g * k * a) = f (g * a)
    rw [h_word]
    exact hk (g * a)

end New

end Linearity

/-!
## Unfolding class sums along an orbit

The class sum of the number of points of `Γ e ∩ g K e` is the class sum of `1` for the preimages of
`Γ` and `K` in the stabiliser `H` of `e`.
-/

section OrbitClassSum

open MulAction DoubleCoset Function Finset New.HasFiniteType

open Classical in
/-- Let `ι` embed `H` with image the stabiliser of `e`, let `Δ`, `L` be the preimages of `Γ`, `K`,
and let `ι h = a⁻¹ g k` with `a ∈ Γ`, `k ∈ K`. Among the `γ ∈ Γ` with `g⁻¹ γ (ι d) ∈ K`, those with
`γ • e = a • e` are as many as the elements of `Δ ∩ h L h⁻¹` if `Δ h L = Δ d L`, and there are none
otherwise. -/
lemma New.card_filter_smul_eq_ite_card_classAut {G H X : Type*} [Group G] [Group H] [MulAction G X]
    [TopologicalSpace H] {Γ K : Subgroup G} {Δ L : Subgroup H} [HasFiniteType Δ L] {e : X}
    {ι : H →* G} (hι : Injective ι) (he : stabilizer G e = ι.range) (hΔ : Δ = Γ.comap ι)
    (hL : L = K.comap ι) {g a k : G} {h d : H} (ha : a ∈ Γ) (hk : k ∈ K) (hh : ι h = a⁻¹ * g * k)
    {T : Finset G} (mem_T : ∀ γ : G, γ ∈ T ↔ γ ∈ Γ ∧ g⁻¹ * γ * ι d ∈ K) :
    #{γ ∈ T | a • e = γ • e} =
      if DoubleCoset.mk Δ L h = DoubleCoset.mk Δ L d then Nat.card (classAut Δ L h) else 0 := by
  obtain ⟨s, mem_s, card_s⟩ := exists_transporter Δ (u := id) injective_id
    (fun x _ ↦ ⟨x, rfl⟩) L h d
  rw [← card_s]
  symm
  have h_fix (δ : H) : ι δ • e = e := by
    rw [← mem_stabilizer_iff, he]
    exact ⟨δ, rfl⟩
  have h_K (δ : H) : h⁻¹ * δ * d ∈ L ↔ g⁻¹ * (a * ι δ) * ι d ∈ K := by
    have h_word : ι (h⁻¹ * δ * d) = k⁻¹ * (g⁻¹ * (a * ι δ) * ι d) := by
      simp [hh, mul_assoc]
    rw [hL, Subgroup.mem_comap, h_word, K.mul_mem_cancel_left (inv_mem hk)]
  have h_Γ (δ : H) : δ ∈ Δ ↔ a * ι δ ∈ Γ := by
    rw [hΔ, Subgroup.mem_comap, Γ.mul_mem_cancel_left ha]
  refine card_bij (fun δ _ ↦ a * ι δ) (fun δ hδ ↦ ?_) (fun δ _ δ' _ heq ↦ ?_) fun γ hγ ↦ ?_
  · obtain ⟨hδ_Δ, hδ_L⟩ := (mem_s δ).1 hδ
    exact mem_filter.2 ⟨(mem_T _).2 ⟨(h_Γ δ).1 hδ_Δ, (h_K δ).1 hδ_L⟩, by rw [mul_smul, h_fix]⟩
  · exact hι (mul_left_cancel heq)
  · obtain ⟨hγ_T, hγ_e⟩ := mem_filter.1 hγ
    have h_stab : a⁻¹ * γ ∈ stabilizer G e := by
      rw [mem_stabilizer_iff, mul_smul, ← hγ_e, inv_smul_smul]
    rw [he] at h_stab
    obtain ⟨δ, hδ⟩ := h_stab
    have h_back : a * ι δ = γ := by rw [hδ, mul_inv_cancel_left]
    rw [← h_back] at hγ_T
    obtain ⟨hδ_Γ, hδ_K⟩ := (mem_T _).1 hγ_T
    exact ⟨δ, (mem_s δ).2 ⟨(h_Γ δ).2 hδ_Γ, (h_K δ).2 hδ_K⟩, h_back⟩

open Classical in
/-- The class sum of the function that is `#(Γ ∩ g K g⁻¹)` on the double coset `Γ g₀ K` and `0`
elsewhere is `1`. -/
lemma New.classSum_ite_card_classAut {G : Type*} [Group G] [TopologicalSpace G] {Γ K : Subgroup G}
    [HasFiniteType Γ K] (g₀ : G) :
    classSum Γ K (fun g : G ↦ ((if DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K g₀ then
      Nat.card (classAut Γ K g) else 0 : ℕ) : ℝ)) = 1 := by
  have h_term (c : DoubleCoset.Quotient (Γ : Set G) K) :
      (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ •
        ((if DoubleCoset.mk Γ K c.out = DoubleCoset.mk Γ K g₀ then
          Nat.card (classAut Γ K c.out) else 0 : ℕ) : ℝ) =
        if c = DoubleCoset.mk Γ K g₀ then 1 else 0 := by
    have h_pos : (Nat.card (classAut Γ K c.out) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [DoubleCoset.out_eq' c, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    split_ifs
    · exact inv_mul_cancel₀ h_pos
    · rw [Nat.cast_zero, mul_zero]
  rw [classSum_eq_sum, sum_congr rfl fun c _ ↦ h_term c, sum_ite_eq' univ, ite_eq_left (mem_univ _)]

open Classical in
/-- Let `S = Γ e ∩ g K e`, and let `T h` be the set of `γ ∈ Γ` with `g⁻¹ γ (ι h) ∈ K`. Then the
indicator of `S` is the sum, over the classes `d` of `(Δ, L)` and the `γ ∈ T d`, of point masses
`1 / #(Δ ∩ d L d⁻¹)` at `γ • e`. -/
lemma New.indicator_orbit_eq_sum {G H X : Type*} [Group G] [Group H] [MulAction G X]
    [TopologicalSpace H] {Γ K : Subgroup G} {Δ L : Subgroup H} [HasFiniteType Δ L] {e : X}
    {ι : H →* G} (hι : Injective ι) (he : stabilizer G e = ι.range) (hΔ : Δ = Γ.comap ι)
    (hL : L = K.comap ι) {g : G} {S : Set X}
    (hS : ∀ y : X, y ∈ S ↔ y ∈ orbit Γ e ∧ g⁻¹ • y ∈ orbit K e) {T : H → Finset G}
    (mem_T : ∀ (h : H) (γ : G), γ ∈ T h ↔ γ ∈ Γ ∧ g⁻¹ * γ * ι h ∈ K) (y : X) :
    S.indicator 1 y = ∑ d : DoubleCosets Δ L, ∑ γ ∈ T d.out,
      if y = γ • e then (Nat.card (classAut Δ L d.out) : ℝ)⁻¹ else 0 := by
  have h_fix (δ : H) : ι δ • e = e := by
    rw [← mem_stabilizer_iff, he]
    exact ⟨δ, rfl⟩
  by_cases hy : y ∈ S
  swap
  · rw [Set.indicator_of_notMem hy]
    refine (sum_eq_zero fun d _ ↦ sum_eq_zero fun γ hγ ↦ ite_eq_right fun h_eq ↦ hy ?_).symm
    obtain ⟨h_Γ, h_K⟩ := (mem_T _ γ).1 hγ
    have h_move : g⁻¹ • y = (g⁻¹ * γ * ι d.out) • e := by
      rw [h_eq, mul_smul, mul_smul, h_fix]
    exact (hS y).2 ⟨⟨⟨γ, h_Γ⟩, h_eq.symm⟩, ⟨⟨_, h_K⟩, h_move.symm⟩⟩
  obtain ⟨⟨⟨a, ha⟩, h_a⟩, ⟨⟨k, hk⟩, h_k⟩⟩ := (hS y).1 hy
  change a • e = y at h_a
  change k • e = g⁻¹ • y at h_k
  subst h_a
  have h_stab : a⁻¹ * g * k ∈ stabilizer G e := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, h_k, smul_inv_smul, inv_smul_smul]
  rw [he] at h_stab
  obtain ⟨h, hh⟩ := h_stab
  have h_inner (d : DoubleCosets Δ L) :
      (∑ γ ∈ T d.out, if a • e = γ • e then (Nat.card (classAut Δ L d.out) : ℝ)⁻¹ else 0) =
        if DoubleCoset.mk Δ L h = d then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul,
      card_filter_smul_eq_ite_card_classAut hι he hΔ hL ha hk hh (mem_T _),
      DoubleCoset.out_eq' d]
    split_ifs with hd
    · rw [card_classAut_out h, hd]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    · rw [Nat.cast_zero, zero_mul]
  rw [Set.indicator_of_mem hy, sum_congr rfl fun d _ ↦ h_inner d, sum_ite_eq univ,
    ite_eq_left (mem_univ _), Pi.one_apply]

open Pointwise in
/-- Let `G` act on `X`, let `ι` embed `H` with image the stabiliser of `e`, and let `Δ`, `L` be the
preimages of `Γ`, `K`. Then the class sum for `(Γ, K)` of the number of points of `Γ e ∩ g K e` is
the class sum of `1` for `(Δ, L)`. -/
lemma New.classSum_card_orbit (G H : Type*) {X : Type*} [Group G] [Group H] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace H] {Γ K : Subgroup G} {Δ L : Subgroup H}
    [HasFiniteType Γ K] [HasFiniteType Δ L] (e : X) (ι : H →* G) (hι : Injective ι)
    (he : stabilizer G e = ι.range) (hΔ : Δ = Γ.comap ι) (hL : L = K.comap ι) :
    classSum Γ K (fun g : G ↦ ((orbit Γ e ∩ g • orbit K e).ncard : ℝ)) = classSum Δ L 1 := by
  classical
  let cls (d : DoubleCoset.Quotient (Δ : Set H) L) : DoubleCoset.Quotient (Γ : Set G) K :=
    DoubleCoset.mk Γ K (ι d.out)
  have h_fix (h : H) : ι h • e = e := by
    rw [← mem_stabilizer_iff, he]
    exact ⟨h, rfl⟩
  have h_Δ (δ : H) : δ ∈ Δ ↔ ι δ ∈ Γ := by rw [hΔ]; rfl
  have h_L (l : H) : l ∈ L ↔ ι l ∈ K := by rw [hL]; rfl
  -- for one class `c`, the points of `Γ e ∩ c K e` modulo the stabiliser of `c` are the classes of
  -- `(Δ, L)` above `c`
  have h_key (c : DoubleCoset.Quotient (Γ : Set G) K) :
      ∑ d ∈ univ.filter (fun d ↦ cls d = c), (Nat.card (classAut Δ L d.out) : ℚ)⁻¹ =
        ((orbit Γ e ∩ c.out • orbit K e).ncard : ℚ) / Nat.card (classAut Γ K c.out) := by
    obtain ⟨g, hg⟩ : ∃ g : G, c.out = g := ⟨_, rfl⟩
    have h_cg : DoubleCoset.mk Γ K g = c := by rw [← hg]; exact DoubleCoset.out_eq' c
    rw [hg]
    obtain ⟨Y, hY⟩ : ∃ Y : Set X, orbit Γ e ∩ g • orbit K e = Y := ⟨_, rfl⟩
    rw [hY]
    -- `R y h` says that `y = γ e` with `γ ∈ Γ` and `g⁻¹ γ (ι h) ∈ K`
    let R (y : X) (h : H) : Prop := ∃ γ ∈ Γ, γ • e = y ∧ g⁻¹ * γ * ι h ∈ K
    have h_ex (y : X) (hy : y ∈ Y) : ∃ h, R y h := by
      rw [← hY] at hy
      obtain ⟨⟨⟨a, ha⟩, h_a⟩, h_gy⟩ := hy
      obtain ⟨⟨k, hk⟩, h_k⟩ := Set.mem_smul_set_iff_inv_smul_mem.1 h_gy
      change a • e = y at h_a
      change k • e = g⁻¹ • y at h_k
      have h_stab : a⁻¹ * g * k ∈ stabilizer G e := by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, h_k, smul_inv_smul, ← h_a, inv_smul_smul]
      rw [he] at h_stab
      obtain ⟨h, hh⟩ := h_stab
      have h_word : g⁻¹ * a * ι h = k := by rw [hh]; group
      exact ⟨h, a, ha, h_a, h_word ▸ hk⟩
    have h_memY (y : X) (h : H) (hR : R y h) : y ∈ Y := by
      obtain ⟨γ, hγ, hγy, hγK⟩ := hR
      rw [← hY]
      refine ⟨⟨⟨γ, hγ⟩, hγy⟩, Set.mem_smul_set_iff_inv_smul_mem.2 ⟨⟨_, hγK⟩, ?_⟩⟩
      change (g⁻¹ * γ * ι h) • e = g⁻¹ • y
      rw [mul_smul, h_fix, mul_smul, hγy]
    have h_move (y : X) (h h' : H) (hR : R y h)
        (h_eq : DoubleCoset.mk Δ L h = DoubleCoset.mk Δ L h') : R y h' := by
      obtain ⟨γ, hγ, hγy, hγK⟩ := hR
      obtain ⟨δ, hδ, l, hl, rfl⟩ := DoubleCoset.eq.1 h_eq
      have h_δ : ι δ⁻¹ ∈ Γ := (h_Δ _).1 (inv_mem hδ)
      refine ⟨γ * ι δ⁻¹, mul_mem hγ h_δ, by rw [mul_smul, h_fix, hγy], ?_⟩
      have h_word : g⁻¹ * (γ * ι δ⁻¹) * ι (δ * h * l) = g⁻¹ * γ * ι h * ι l := by
        simp [mul_assoc]
      rw [h_word]
      exact mul_mem hγK ((h_L l).1 hl)
    have h_uniq (y : X) (h h' : H) (hR : R y h) (hR' : R y h') :
        DoubleCoset.mk Δ L h = DoubleCoset.mk Δ L h' := by
      obtain ⟨γ, hγ, hγy, hγK⟩ := hR
      obtain ⟨γ', hγ', hγ'y, hγ'K⟩ := hR'
      have h_stab : γ⁻¹ * γ' ∈ stabilizer G e := by
        rw [mem_stabilizer_iff, mul_smul, hγ'y, ← hγy, inv_smul_smul]
      rw [he] at h_stab
      obtain ⟨δ, hδ⟩ := h_stab
      have hδ_Δ : δ ∈ Δ := (h_Δ δ).2 (hδ ▸ mul_mem (inv_mem hγ) hγ')
      have h_l : h⁻¹ * δ * h' ∈ L := by
        have h_word : ι (h⁻¹ * δ * h') = (g⁻¹ * γ * ι h)⁻¹ * (g⁻¹ * γ' * ι h') := by
          simp [hδ, mul_assoc]
        rw [h_L, h_word]
        exact mul_mem (inv_mem hγK) hγ'K
      exact DoubleCoset.eq.2 ⟨δ⁻¹, inv_mem hδ_Δ, _, h_l, by group⟩
    have h_cls (y : X) (h : H) (hR : R y h) : DoubleCoset.mk Γ K (ι h) = c := by
      obtain ⟨γ, hγ, -, hγK⟩ := hR
      rw [← h_cg]
      exact DoubleCoset.eq.2 ⟨γ, hγ, _, inv_mem hγK, by group⟩
    have : Finite (classAut Γ K g) := HasFiniteType.finite_aut g
    have h_act (s : classAut Γ K g) (y : X) (h : H) (hR : R y h) : R ((s : G) • y) h := by
      obtain ⟨γ, hγ, hγy, hγK⟩ := hR
      obtain ⟨hsΓ, hsK⟩ := mem_classAut.1 s.2
      refine ⟨s * γ, mul_mem hsΓ hγ, by rw [mul_smul, hγy], ?_⟩
      have h_word : g⁻¹ * ((s : G) * γ) * ι h = g⁻¹ * s * g * (g⁻¹ * γ * ι h) := by group
      rw [h_word]
      exact mul_mem hsK hγK
    let : MulAction (classAut Γ K g) Y :=
      { smul := fun s y ↦ ⟨(s : G) • (y : X), by
          obtain ⟨h, hR⟩ := h_ex y y.2
          exact h_memY _ h (h_act s y h hR)⟩
        one_smul := fun y ↦ Subtype.ext (one_smul G (y : X))
        mul_smul := fun s t y ↦ Subtype.ext (mul_smul (s : G) (t : G) (y : X)) }
    choose rep h_rep using fun y : Y ↦ h_ex y y.2
    let φ (y : Y) : DoubleCoset.Quotient (Δ : Set H) L := DoubleCoset.mk Δ L (rep y)
    have h_φ (y : Y) (h : H) (hR : R y h) : φ y = DoubleCoset.mk Δ L h :=
      h_uniq y _ _ (h_rep y) hR
    have h_out (y : Y) : R y (φ y).out :=
      h_move y _ _ (h_rep y) (DoubleCoset.out_eq' (φ y)).symm
    have h_orbit (y y' : Y) : φ y' = φ y ↔ y' ∈ orbit (classAut Γ K g) y := by
      constructor
      · intro h_eq
        obtain ⟨γ, hγ, hγy, hγK⟩ := h_out y
        obtain ⟨γ', hγ', hγ'y, hγ'K⟩ := h_eq ▸ h_out y'
        have h_s : γ' * γ⁻¹ ∈ classAut Γ K g := by
          have h_word : g⁻¹ * (γ' * γ⁻¹) * g =
              (g⁻¹ * γ' * ι (φ y).out) * (g⁻¹ * γ * ι (φ y).out)⁻¹ := by group
          refine mem_classAut.2 ⟨mul_mem hγ' (inv_mem hγ), ?_⟩
          rw [h_word]
          exact mul_mem hγ'K (inv_mem hγK)
        refine ⟨⟨_, h_s⟩, Subtype.ext ?_⟩
        change (γ' * γ⁻¹) • (y : X) = y'
        rw [← hγy, mul_smul, inv_smul_smul, hγ'y]
      · rintro ⟨s, rfl⟩
        exact h_φ _ _ (h_act s y _ (h_rep y))
    have h_stab (y : Y) : Nat.card (classAut Δ L (φ y).out) =
        Nat.card (stabilizer (classAut Γ K g) y) := by
      have h_card : Nat.card (classAut Δ L (φ y).out) = Nat.card (classAut Δ L (rep y)) :=
        (card_classAut_out _).symm
      rw [h_card]
      obtain ⟨γ, hγ, hγy, hγK⟩ := h_rep y
      have h_s (δ : classAut Δ L (rep y)) : γ * ι δ * γ⁻¹ ∈ classAut Γ K g := by
        obtain ⟨hδΔ, hδL⟩ := mem_classAut.1 δ.2
        have h_word : g⁻¹ * (γ * ι δ * γ⁻¹) * g = (g⁻¹ * γ * ι (rep y)) *
            ι ((rep y)⁻¹ * δ * rep y) * (g⁻¹ * γ * ι (rep y))⁻¹ := by
          simp [mul_assoc]
        refine mem_classAut.2 ⟨mul_mem (mul_mem hγ ((h_Δ _).1 hδΔ)) (inv_mem hγ), ?_⟩
        rw [h_word]
        exact mul_mem (mul_mem hγK ((h_L _).1 hδL)) (inv_mem hγK)
      have h_fixes (δ : classAut Δ L (rep y)) :
          (⟨_, h_s δ⟩ : classAut Γ K g) • y = y := by
        refine Subtype.ext ?_
        change (γ * ι δ * γ⁻¹) • (y : X) = y
        rw [← hγy, mul_smul, mul_smul, inv_smul_smul, h_fix]
      let θ (δ : classAut Δ L (rep y)) : stabilizer (classAut Γ K g) y :=
        ⟨⟨_, h_s δ⟩, h_fixes δ⟩
      refine Nat.card_eq_of_bijective θ ⟨fun δ δ' h_eq ↦ ?_, fun s ↦ ?_⟩
      · have h_val : γ * ι δ * γ⁻¹ = γ * ι δ' * γ⁻¹ :=
          congrArg (fun t : stabilizer (classAut Γ K g) y ↦ ((t : classAut Γ K g) : G)) h_eq
        exact Subtype.ext (hι (mul_left_cancel (mul_right_cancel h_val)))
      · obtain ⟨⟨s, hs⟩, hsy⟩ := s
        have h_sy : s • (y : X) = y := congrArg Subtype.val hsy
        have h_e : γ⁻¹ * s * γ ∈ stabilizer G e := by
          rw [mem_stabilizer_iff, mul_smul, mul_smul, hγy, h_sy, ← hγy, inv_smul_smul]
        rw [he] at h_e
        obtain ⟨δ, hδ⟩ := h_e
        obtain ⟨hsΓ, hsK⟩ := mem_classAut.1 hs
        have hδΔ : δ ∈ Δ := (h_Δ δ).2 (hδ ▸ mul_mem (mul_mem (inv_mem hγ) hsΓ) hγ)
        have hδL : (rep y)⁻¹ * δ * rep y ∈ L := by
          have h_word : ι ((rep y)⁻¹ * δ * rep y) =
              (g⁻¹ * γ * ι (rep y))⁻¹ * (g⁻¹ * s * g) * (g⁻¹ * γ * ι (rep y)) := by
            simp [hδ, mul_assoc]
          rw [h_L, h_word]
          exact mul_mem (mul_mem (inv_mem hγK) hsK) hγK
        refine ⟨⟨δ, mem_classAut.2 ⟨hδΔ, hδL⟩⟩, Subtype.ext (Subtype.ext ?_)⟩
        change γ * ι δ * γ⁻¹ = s
        rw [hδ]
        group
    -- `Y` is finite, since each of its points is `γ e` with `γ` in a finite transporter
    have h_trans (d : DoubleCoset.Quotient (Δ : Set H) L) :
        ∃ s : Finset G, ∀ γ : G, γ ∈ s ↔ γ ∈ Γ ∧ g⁻¹ * γ * ι d.out ∈ K := by
      obtain ⟨s, hs, -⟩ := exists_transporter Γ (u := id) injective_id
        (fun x _ ↦ ⟨x, rfl⟩) K g (ι d.out)
      exact ⟨s, hs⟩
    choose T hT using h_trans
    have hY_fin : Y.Finite := by
      refine (Set.finite_iUnion fun d ↦ (T d).finite_toSet.image fun γ ↦ γ • e).subset
        fun y hy ↦ ?_
      obtain ⟨γ, hγ, hγy, hγK⟩ := h_out ⟨y, hy⟩
      exact Set.mem_iUnion.2 ⟨φ ⟨y, hy⟩, γ, (hT _ _).2 ⟨hγ, hγK⟩, hγy⟩
    have : Fintype Y := hY_fin.fintype
    have h_maps (y : Y) : φ y ∈ univ.filter (fun d ↦ cls d = c) :=
      mem_filter.2 ⟨mem_univ _, h_cls y _ (h_out y)⟩
    have h_onto : ∀ d ∈ univ.filter (fun d ↦ cls d = c), ∃ y, φ y = d := by
      intro d hd
      obtain ⟨a, ha, k, hk, h_dec⟩ := DoubleCoset.eq.1 (h_cg.trans (mem_filter.1 hd).2.symm)
      have h_R : R (a⁻¹ • e) d.out := by
        refine ⟨a⁻¹, inv_mem ha, rfl, ?_⟩
        have h_word : g⁻¹ * a⁻¹ * ι d.out = k := by rw [h_dec]; group
        rw [h_word]
        exact hk
      exact ⟨⟨_, h_memY _ _ h_R⟩, (h_φ _ _ h_R).trans (DoubleCoset.out_eq' d)⟩
    rw [sum_inv_eq_card_div_of_orbits φ _ (fun d ↦ Nat.card (classAut Δ L d.out)) h_maps h_onto
      h_orbit h_stab, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  -- add up over the classes of `(Γ, K)`
  rw [classSum_eq_sum, classSum_eq_sum,
    ← sum_fiberwise univ cls (fun d ↦ (Nat.card (classAut Δ L d.out) : ℚ)⁻¹ • (1 : H → ℝ) d.out)]
  refine sum_congr rfl fun c _ ↦ ?_
  have h_real := congrArg (fun q : ℚ ↦ (q : ℝ)) (h_key c)
  push_cast at h_real
  simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, Pi.one_apply, mul_one]
  rw [h_real, div_eq_inv_mul]

end OrbitClassSum

/-!
## Smooth and unitary representations and the mean over a compact subgroup

The mean of `x` over `H` is the average of `ρ g x` over the cosets of a subgroup of finite index
that fixes `x`.
-/

section CompactMean

open Subgroup Topology ComplexOrder DoubleCoset Module Finset

namespace New

section Unitary

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- The sesquilinear form `B` is positive definite and invariant under `ρ`. -/
structure IsUnitary (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  /-- `B x x` is a positive real number for `x ≠ 0`. -/
  pos (x : V) (hx : x ≠ 0) : 0 < B x x
  /-- Every `ρ g` preserves `B`. -/
  map_map_eq (g : G) (x y : V) : B (ρ g x) (ρ g y) = B x y

variable {ρ} in
/-- For a `ρ`-invariant scalar product `B`, the adjoint of `ρ g` is `ρ g⁻¹`. -/
lemma IsUnitary.adjoint_eq_inv {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (g : G) (x y : V) :
    B (ρ g x) y = B x (ρ g⁻¹ y) := by
  have h := hB.map_map_eq g x (ρ g⁻¹ y)
  rwa [ρ.self_inv_apply] at h

end Unitary

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (H : Subgroup G) {x : V} [TopologicalSpace G]

/-- The representation `ρ` is smooth: every vector is fixed by all `g` in some neighbourhood
of `1`. -/
class IsSmoothRep (ρ : Representation ℂ G V) : Prop where
  /-- The vector `x` is fixed by all `g` in some neighbourhood of `1`. -/
  eventually_fixed (x : V) : ∀ᶠ g : G in 𝓝 1, ρ g x = x

/-- A complex vector space is a rational vector space, so class integrals can take values in it. -/
local instance : Module ℚ V := .restrictScalars ℚ ℂ V

/-- There is one double coset `{1} \ G / G`. -/
instance : Unique (DoubleCoset.Quotient ({1} : Set G) (Set.univ : Set G)) where
  default := DoubleCoset.mk ⊥ ⊤ 1
  uniq q := Quot.ind (β := fun q ↦ q = DoubleCoset.mk ⊥ ⊤ 1) (fun a ↦
    (DoubleCoset.eq (H := ⊥) (K := ⊤)).2
    ⟨1, one_mem _, a⁻¹, mem_top _, by group⟩) q

/-! ### The averaging operator at a given level -/

/-- The average of `ρ g x` over the cosets `g M` of `H`. -/
def cosetMean (M : Subgroup H) (x : V) : V :=
  (M.index : ℂ)⁻¹ • cosetIntegral M fun g : H ↦ ρ (g : G) x

omit [TopologicalSpace G] in
/-- If `M` fixes `x`, the orbit map `g ↦ ρ g x` is right `M`-invariant. -/
lemma orbit_mul_of_fixes {M : Subgroup H} (hM : ∀ m ∈ M, ρ (m : G) x = x) (g : H) (m : M) :
    ρ ((g * m : H) : G) x = ρ (g : G) x := by
  rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hM m m.2]

omit [TopologicalSpace G] in
/-- Refining the level does not change the average. -/
lemma cosetMean_of_le {N M : Subgroup H} [N.FiniteIndex] (h_le : N ≤ M)
    (hM : ∀ m ∈ M, ρ (m : G) x = x) : cosetMean ρ H N x = cosetMean ρ H M x := by
  have : M.FiniteIndex := finiteIndex_of_le h_le
  have : Fintype (H ⧸ N) := Fintype.ofFinite _
  have : Fintype (H ⧸ M) := Fintype.ofFinite _
  have : Fintype (M ⧸ N.subgroupOf M) := Fintype.ofFinite _
  have h_point (q : H ⧸ N) : ρ ((q.out : H) : G) x =
      ρ (((quotientEquivProdOfLE h_le q).1.out : H) : G) x := by
    have h_fst : (quotientEquivProdOfLE h_le q).1 = (q.out : H ⧸ M) := by
      conv_lhs => rw [← q.out_eq']
      rfl
    rw [h_fst]
    exact (apply_out_mk (K := M) (φ := fun g : H ↦ ρ (g : G) x)
      (orbit_mul_of_fixes ρ H hM) q.out).symm
  have h_sum : cosetIntegral N (fun g : H ↦ ρ (g : G) x) =
      (N.relIndex M : ℂ) • cosetIntegral M (fun g : H ↦ ρ (g : G) x) := by
    have h_card : N.relIndex M = Fintype.card (M ⧸ N.subgroupOf M) := Nat.card_eq_fintype_card
    rw [cosetIntegral, cosetIntegral, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      sum_congr rfl fun q _ ↦ h_point q,
      (quotientEquivProdOfLE h_le).sum_comp (fun p ↦ ρ ((p.1.out : H) : G) x),
      Fintype.sum_prod_type]
    simp only [sum_const, card_univ, ← h_card, ← smul_sum, Nat.cast_smul_eq_nsmul]
  have h_ne : (N.relIndex M : ℂ) ≠ 0 := by
    have : N.relIndex M ≠ 0 := by
      intro h0
      have h_idx := relIndex_mul_index h_le
      rw [h0, zero_mul] at h_idx
      exact FiniteIndex.index_ne_zero h_idx.symm
    exact Nat.cast_ne_zero.2 this
  rw [cosetMean, cosetMean, h_sum, smul_smul, ← relIndex_mul_index h_le, Nat.cast_mul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ h_ne, one_mul]

omit [TopologicalSpace G] in
/-- Any two levels fixing `x` give the same average. -/
lemma cosetMean_congr {M N : Subgroup H} [M.FiniteIndex] [N.FiniteIndex]
    (hM : ∀ m ∈ M, ρ (m : G) x = x) (hN : ∀ n ∈ N, ρ (n : G) x = x) :
    cosetMean ρ H M x = cosetMean ρ H N x :=
  (cosetMean_of_le ρ H inf_le_left hM).symm.trans (cosetMean_of_le ρ H inf_le_right hN)

omit [TopologicalSpace G] in
lemma cosetMean_add (M : Subgroup H) [M.FiniteIndex] (x y : V) :
    cosetMean ρ H M (x + y) = cosetMean ρ H M x + cosetMean ρ H M y := by
  have : Fintype (H ⧸ M) := Fintype.ofFinite _
  simp only [cosetMean, cosetIntegral, finsum_eq_sum_of_fintype, map_add, sum_add_distrib,
    smul_add]

omit [TopologicalSpace G] in
lemma cosetMean_smul (M : Subgroup H) [M.FiniteIndex] (c : ℂ) (x : V) :
    cosetMean ρ H M (c • x) = c • cosetMean ρ H M x := by
  have : Fintype (H ⧸ M) := Fintype.ofFinite _
  simp only [cosetMean, cosetIntegral, finsum_eq_sum_of_fintype, map_smul, ← smul_sum]
  exact smul_comm _ _ _

/-! ### The level of a vector -/

/-- The elements of `H` that fix `x`. -/
def fixer (x : V) : Subgroup H where
  carrier := {h : H | ρ (h : G) x = x}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb ↦ by
    change ρ (a : G) x = x at ha
    change ρ (b : G) x = x at hb
    change ρ ((a : G) * (b : G)) x = x
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := fun {a} ha ↦ by
    have h := ρ.inv_self_apply (a : G) x
    rwa [show ρ (a : G) x = x from ha] at h

variable [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace H]

lemma isOpen_fixer (x : V) : IsOpen (fixer ρ H x : Set H) :=
  isOpen_of_mem_nhds _ (g := 1)
    ((continuous_subtype_val.tendsto' (1 : H) (1 : G) rfl).eventually
      (IsSmoothRep.eventually_fixed (ρ := ρ) x))

/-- The largest normal subgroup of `H` that fixes `x`. -/
def meanLevel (x : V) : Subgroup H := (fixer ρ H x).normalCore

instance (x : V) : (meanLevel ρ H x).Normal := normalCore_normal _

instance (x : V) : (meanLevel ρ H x).FiniteIndex := by
  have : Finite (H ⧸ fixer ρ H x) := quotient_finite_of_isOpen _ (isOpen_fixer ρ H x)
  have : (fixer ρ H x).FiniteIndex := finiteIndex_of_finite_quotient
  unfold meanLevel
  infer_instance

lemma isOpen_meanLevel (x : V) : IsOpen (meanLevel ρ H x : Set H) :=
  isOpen_of_isClosed_of_finiteIndex _
    (normalCore_isClosed _ (isClosed_of_isOpen _ (isOpen_fixer ρ H x)))

lemma meanLevel_fixes (x : V) : ∀ m ∈ meanLevel ρ H x, ρ (m : G) x = x :=
  fun _ hm ↦ normalCore_le (fixer ρ H x) hm

/-- The mean of `ρ` over a compact subgroup `H`: the average of `ρ g x` over the cosets of the level
of `x`. -/
@[irreducible] def compactMean : Module.End ℂ V where
  toFun x := cosetMean ρ H (meanLevel ρ H x) x
  map_add' x y := by
    change cosetMean ρ H (meanLevel ρ H (x + y)) (x + y) =
      cosetMean ρ H (meanLevel ρ H x) x + cosetMean ρ H (meanLevel ρ H y) y
    have hx : ∀ m ∈ meanLevel ρ H x ⊓ meanLevel ρ H y, ρ (m : G) x = x :=
      fun m hm ↦ meanLevel_fixes ρ H x m hm.1
    have hy : ∀ m ∈ meanLevel ρ H x ⊓ meanLevel ρ H y, ρ (m : G) y = y :=
      fun m hm ↦ meanLevel_fixes ρ H y m hm.2
    have hxy : ∀ m ∈ meanLevel ρ H x ⊓ meanLevel ρ H y, ρ (m : G) (x + y) = x + y :=
      fun m hm ↦ by rw [map_add, hx m hm, hy m hm]
    rw [cosetMean_congr ρ H (meanLevel_fixes ρ H (x + y)) hxy, cosetMean_add,
      cosetMean_congr ρ H hx (meanLevel_fixes ρ H x),
      cosetMean_congr ρ H hy (meanLevel_fixes ρ H y)]
  map_smul' c x := by
    change cosetMean ρ H (meanLevel ρ H (c • x)) (c • x) = c • cosetMean ρ H (meanLevel ρ H x) x
    have hc : ∀ m ∈ meanLevel ρ H x, ρ (m : G) (c • x) = c • x :=
      fun m hm ↦ by rw [map_smul, meanLevel_fixes ρ H x m hm]
    rw [cosetMean_congr ρ H (meanLevel_fixes ρ H (c • x)) hc, cosetMean_smul]

variable {ρ H}

/-- The mean can be computed at any level of finite index that fixes `x`. -/
lemma compactMean_eq_cosetMean (M : Subgroup H) [M.FiniteIndex] (hM : ∀ m ∈ M, ρ (m : G) x = x) :
    compactMean ρ H x = cosetMean ρ H M x := by
  unfold compactMean
  exact cosetMean_congr ρ H (meanLevel_fixes ρ H x) hM

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace H] in
/-- For a normal level, the coset integral of the orbit map is also invariant under right
translation of the variable. -/
lemma cosetIntegral_orbit_mul_right {M : Subgroup H} [M.Normal] (hM : ∀ m ∈ M, ρ (m : G) x = x)
    (h : H) :
    cosetIntegral M (fun g : H ↦ ρ ((g * h : H) : G) x) =
      cosetIntegral M (fun g : H ↦ ρ (g : G) x) := by
  have h_inv : ∀ (g : H) (m : M), ρ ((h * (g * m) : H) : G) x = ρ ((h * g : H) : G) x :=
    fun g m ↦ by rw [← mul_assoc]; exact orbit_mul_of_fixes ρ H hM _ m
  have h_surj : Function.Surjective (MulAut.conj h⁻¹).toMonoidHom := (MulAut.conj h⁻¹).surjective
  have h_mem (g : H) : (MulAut.conj h⁻¹).toMonoidHom g ∈ M ↔ g ∈ M := by
    show h⁻¹ * g * h⁻¹⁻¹ ∈ M ↔ g ∈ M
    rw [inv_inv]
    refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
    · have h' := Subgroup.Normal.conj_mem ‹M.Normal› _ hg h
      simpa [mul_assoc] using h'
    · simpa using Subgroup.Normal.conj_mem ‹M.Normal› _ hg h⁻¹
  have h_word : (fun g : H ↦ ρ ((g * h : H) : G) x) =
      fun g ↦ (fun y : H ↦ ρ ((h * y : H) : G) x) ((MulAut.conj h⁻¹).toMonoidHom g) := by
    funext g
    have : h * (h⁻¹ * g * h⁻¹⁻¹) = g * h := by group
    exact congrArg (fun y : H ↦ ρ (y : G) x) this.symm
  rw [h_word]
  exact (cosetIntegral_comp (K := M) (J := M) (φ := fun y : H ↦ ρ ((h * y : H) : G) x)
    (MulAut.conj h⁻¹).toMonoidHom h_inv h_surj h_mem).trans
    (cosetIntegral_translate (K := M) (φ := fun y : H ↦ ρ (y : G) x)
      (orbit_mul_of_fixes ρ H hM) h)

/-! ### The mean as a class integral -/

/-- For a compact group `G` the pair `({1}, G)` has finite type. -/
instance [CompactSpace G] : HasFiniteType (⊥ : Subgroup G) ⊤ where
  finite_classes := by
    have : Unique (DoubleCoset.Quotient ((⊥ : Subgroup G) : Set G) (⊤ : Subgroup G)) :=
      inferInstanceAs (Unique (DoubleCoset.Quotient ({1} : Set G) (Set.univ : Set G)))
    infer_instance
  finite_aut g := by
    have h_bot : classAut (⊥ : Subgroup G) ⊤ g = ⊥ := bot_inf_eq _
    rw [h_bot]
    infer_instance
  isOpen := isOpen_univ
  isCompact := isCompact_univ

/-- The two-sided orbit function `(a, b) ↦ ρ ((a h)⁻¹ (b k)) x` is invariant under right
translation by the level of `x` in both variables. -/
lemma mean_orbit_mul (h k : H) (p m : H × H)
    (hm : m ∈ (meanLevel ρ H x).prod (meanLevel ρ H x)) :
    ρ ((((p * m).1 * h)⁻¹ * ((p * m).2 * k) : H) : G) x =
      ρ (((p.1 * h)⁻¹ * (p.2 * k) : H) : G) x := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_prod.1 hm
  have hN : (meanLevel ρ H x).Normal := inferInstance
  have ha : h⁻¹ * m.1⁻¹ * h ∈ meanLevel ρ H x := by
    simpa using hN.conj_mem _ (inv_mem h1) h⁻¹
  have hb : k⁻¹ * m.2 * k ∈ meanLevel ρ H x := by simpa using hN.conj_mem _ h2 k⁻¹
  obtain ⟨y, hy⟩ : ∃ y : H, (p.1 * h)⁻¹ * (p.2 * k) = y := ⟨_, rfl⟩
  have h_word : ((p * m).1 * h)⁻¹ * ((p * m).2 * k) =
      y * (y⁻¹ * (h⁻¹ * m.1⁻¹ * h) * y * (k⁻¹ * m.2 * k)) := by
    rw [← hy, Prod.fst_mul, Prod.snd_mul]
    group
  have h_mem : y⁻¹ * (h⁻¹ * m.1⁻¹ * h) * y * (k⁻¹ * m.2 * k) ∈ meanLevel ρ H x := by
    refine mul_mem ?_ hb
    simpa using hN.conj_mem _ ha y⁻¹
  rw [h_word, hy]
  exact orbit_mul_of_fixes ρ H (meanLevel_fixes ρ H x) y ⟨_, h_mem⟩

/-- Composed with any map `L`, the two-sided orbit function is smooth on `H × H`. -/
lemma mean_orbit_smooth {U : Type*} (L : V → U) (h k : H) {F : H × H → U}
    (hF : ∀ p : H × H, F p = L (ρ (((p.1 * h)⁻¹ * (p.2 * k) : H) : G) x)) :
    F ∈ smoothInvariants (⊥ : Subgroup (H × H)) := by
  refine ⟨fun γ hγ g ↦ by rw [mem_bot.1 hγ, one_mul], ?_⟩
  have h_le : (meanLevel ρ H x).prod (meanLevel ρ H x) ≤ rightStabilizer F := fun m hm p ↦ by
    rw [hF, hF, mean_orbit_mul h k p m hm]
  refine isOpen_mono h_le ?_
  rw [Subgroup.coe_prod]
  exact (isOpen_meanLevel ρ H x).prod (isOpen_meanLevel ρ H x)

/-- For `ρ` smooth and `H` compact, the function `(a, b) ↦ ρ (a⁻¹ b) x` on `H × H` lies in
`smoothInvariants ⊥`. -/
lemma orbit_mem_smoothInvariants (x : V) :
    (fun p : H × H ↦ ρ (p.1⁻¹ * p.2) x) ∈ smoothInvariants ⊥ :=
  mean_orbit_smooth (ρ := ρ) (x := x) id 1 1 fun p ↦ by
    rw [mul_one, mul_one]
    rfl

/-- An additive map `L` applied to the mean of `x` over `H` is the mean of
`L (ρ (h⁻¹ a⁻¹ b k) x)` over `(a, b) ∈ H × H`, for any `h, k ∈ H`. -/
lemma map_compactMean (L : V →+ W) (h k : H) {F : H × H → W}
    (hF : ∀ p : H × H, F p = L (ρ ((p.1 * h)⁻¹ * (p.2 * k)) x)) :
    L (compactMean ρ H x) = classIntegral ⊥ ⊤ F := by
  obtain ⟨M, hM⟩ : ∃ M : Subgroup H, meanLevel ρ H x = M := ⟨_, rfl⟩
  have : M.Normal := hM ▸ inferInstance
  have : M.FiniteIndex := hM ▸ inferInstance
  have : Fintype (H ⧸ M) := Fintype.ofFinite _
  have h_fix : ∀ m ∈ M, ρ (m : G) x = x := hM ▸ meanLevel_fixes ρ H x
  have hF' : ∀ p : H × H, F p = L (ρ (((p.1 * h)⁻¹ * (p.2 * k) : H) : G) x) := fun p ↦ hF p
  obtain ⟨C, hC⟩ : ∃ C : W, L (cosetIntegral M fun g : H ↦ ρ (g : G) x) = C := ⟨_, rfl⟩
  -- summing over the translates of the second variable makes `F` constant
  have h_const (p : H × H) : ∑ q : H ⧸ M, F (p * (1, q.out)) = C := by
    obtain ⟨a, ha⟩ : ∃ a : H, (p.1 * h)⁻¹ * p.2 = a := ⟨_, rfl⟩
    have h_term (q : H ⧸ M) : F (p * (1, q.out)) = L (ρ ((a * q.out * k : H) : G) x) := by
      have h_arg : ((p * (1, q.out)).1 * h)⁻¹ * ((p * (1, q.out)).2 * k) = a * q.out * k := by
        rw [← ha, Prod.fst_mul, Prod.snd_mul]
        simp [mul_assoc]
      rw [hF', h_arg]
    have h_inv : ∀ (g : H) (m : M), ρ ((g * m * k : H) : G) x = ρ ((g * k : H) : G) x := by
      intro g m
      have h_word : g * m * k = g * k * (k⁻¹ * m * k) := by group
      have h_mem : k⁻¹ * (m : H) * k ∈ M := by
        simpa using Subgroup.Normal.conj_mem ‹M.Normal› _ m.2 k⁻¹
      rw [h_word]
      exact orbit_mul_of_fixes ρ H h_fix _ ⟨_, h_mem⟩
    have h_sum : ∑ q : H ⧸ M, ρ ((a * q.out * k : H) : G) x =
        cosetIntegral M fun g : H ↦ ρ (g : G) x := by
      rw [← finsum_eq_sum_of_fintype]
      exact (cosetIntegral_translate (K := M) (φ := fun g : H ↦ ρ ((g * k : H) : G) x)
        h_inv a).trans (cosetIntegral_orbit_mul_right h_fix k)
    rw [sum_congr rfl fun q _ ↦ h_term q, ← map_sum, h_sum, hC]
  have h_smooth : F ∈ smoothInvariants (⊥ : Subgroup (H × H)) :=
    mean_orbit_smooth (ρ := ρ) (x := x) L h k hF'
  have h_int : classIntegral ⊥ ⊤ (fun _ : H × H ↦ C) =
      ∑ _q : H ⧸ M, classIntegral ⊥ ⊤ F :=
    classIntegral_sum (univ : Finset (H ⧸ M)) (fun _ ↦ AddMonoidHom.id W) (fun q ↦ (1, q.out))
      (f := fun _ ↦ F) (fun _ ↦ h_smooth) fun p ↦ (h_const p).symm
  have h_C : classIntegral (⊥ : Subgroup (H × H)) ⊤ (fun _ : H × H ↦ C) = C := by
    have : Unique (DoubleCoset.Quotient ((⊥ : Subgroup (H × H)) : Set (H × H))
        (⊤ : Subgroup (H × H))) :=
      inferInstanceAs (Unique (DoubleCoset.Quotient ({1} : Set (H × H)) (Set.univ : Set (H × H))))
    rw [classIntegral_eq_classSum fun _ _ _ ↦ rfl]
    simp [classSum, finsum_unique, classAut]
  rw [h_C, sum_const, card_univ, ← Nat.card_eq_fintype_card, ← index_eq_card] at h_int
  have h_rat : (M.index : ℂ)⁻¹ • cosetIntegral M (fun g : H ↦ ρ (g : G) x) =
      (M.index : ℚ)⁻¹ • cosetIntegral M (fun g : H ↦ ρ (g : G) x) := by
    change _ = ((algebraMap ℚ ℂ (M.index : ℚ)⁻¹ : ℂ) • (cosetIntegral M (fun g : H ↦ ρ (g : G) x) : V))
    rw [map_inv₀, map_natCast]
  have h_ne : (M.index : ℚ) ≠ 0 := Nat.cast_ne_zero.2 FiniteIndex.index_ne_zero
  rw [compactMean_eq_cosetMean M h_fix, cosetMean, h_rat, map_rat_smul, hC, h_int,
    ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ h_ne]

/-! ### Properties of the mean -/

/-- The mean over `H` of any vector is fixed by `H`. -/
@[simp] lemma apply_compactMean {h : G} (hh : h ∈ H) (x : V) :
    ρ h (compactMean ρ H x) = compactMean ρ H x := by
  have : Fintype (H ⧸ meanLevel ρ H x) := Fintype.ofFinite _
  have h_fix := meanLevel_fixes ρ H x
  have h_move : ρ h (cosetIntegral (meanLevel ρ H x) fun g : H ↦ ρ (g : G) x) =
      cosetIntegral (meanLevel ρ H x) fun g : H ↦ ρ (g : G) x := by
    refine Eq.trans ?_ (cosetIntegral_translate (K := meanLevel ρ H x)
      (φ := fun g : H ↦ ρ (g : G) x) (orbit_mul_of_fixes ρ H h_fix) ⟨h, hh⟩)
    rw [cosetIntegral, cosetIntegral, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
    exact sum_congr rfl fun q _ ↦ by
      rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  rw [compactMean_eq_cosetMean (meanLevel ρ H x) h_fix, cosetMean, map_smul, h_move]

/-- Vectors in one `H`-orbit have the same mean over `H`. -/
@[simp] lemma compactMean_apply {h : G} (hh : h ∈ H) (x : V) :
    compactMean ρ H (ρ h x) = compactMean ρ H x := by
  have h_fix := meanLevel_fixes ρ H x
  have h_fix' : ∀ m ∈ meanLevel ρ H x, ρ (m : G) (ρ h x) = ρ h x := by
    intro m hm
    have hN : (meanLevel ρ H x).Normal := inferInstance
    have h_conj : (⟨h, hh⟩ : H)⁻¹ * m * ⟨h, hh⟩ ∈ meanLevel ρ H x := by
      simpa using hN.conj_mem _ hm (⟨h, hh⟩ : H)⁻¹
    have h_word : (m : G) * h = h * (((⟨h, hh⟩ : H)⁻¹ * m * ⟨h, hh⟩ : H) : G) := by
      simp [mul_assoc]
    rw [← Module.End.mul_apply, ← map_mul, h_word, map_mul, Module.End.mul_apply,
      h_fix _ h_conj]
  have h_orbit : (fun g : H ↦ ρ (g : G) (ρ h x)) =
      fun g : H ↦ ρ ((g * ⟨h, hh⟩ : H) : G) x := by
    funext g
    rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply]
  rw [compactMean_eq_cosetMean (meanLevel ρ H x) h_fix',
    compactMean_eq_cosetMean (meanLevel ρ H x) h_fix, cosetMean, cosetMean, h_orbit,
    cosetIntegral_orbit_mul_right h_fix]

/-- A semilinear map `φ` that takes the value `c` on the whole `H`-orbit of `x` takes the value `c`
at the mean of `x` over `H`. -/
lemma map_compactMean_of_const {σ : ℂ →+* ℂ} (φ : V →ₛₗ[σ] W) {c : W}
    (h_const : ∀ k ∈ H, φ (ρ k x) = c) : φ (compactMean ρ H x) = c := by
  have : Fintype (H ⧸ meanLevel ρ H x) := Fintype.ofFinite _
  have h_ne : ((meanLevel ρ H x).index : ℂ) ≠ 0 := Nat.cast_ne_zero.2 FiniteIndex.index_ne_zero
  have h_card : (meanLevel ρ H x).index = Fintype.card (H ⧸ meanLevel ρ H x) := by
    rw [index_eq_card, Nat.card_eq_fintype_card]
  rw [compactMean_eq_cosetMean (meanLevel ρ H x) (meanLevel_fixes ρ H x), cosetMean,
    cosetIntegral, finsum_eq_sum_of_fintype, map_smulₛₗ, map_sum,
    sum_congr rfl fun q _ ↦ h_const _ q.out.2, sum_const, card_univ, ← h_card, map_inv₀,
    map_natCast, ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ h_ne]

/-- If `φ` is `K`-invariant and `H ⊆ (g⁻¹ K g) · Stab x`, then `φ ∘ ρ g` takes the same value on `x`
and on its mean over `H`. -/
lemma map_compactMean_of_factor {K : Subgroup G} {φ : V →ₗ[ℂ] W} {g : G}
    (hφ : ∀ k ∈ K, ∀ z : V, φ (ρ k z) = φ z)
    (h_factor : ∀ k ∈ H, ∃ u : G, g * u * g⁻¹ ∈ K ∧ ρ (u⁻¹ * k) x = x) :
    φ (ρ g (compactMean ρ H x)) = φ (ρ g x) := by
  refine map_compactMean_of_const (φ ∘ₗ ρ g) fun k hk ↦ ?_
  obtain ⟨u, hu, h_fix⟩ := h_factor k hk
  have h_word : g * k = g * u * g⁻¹ * (g * (u⁻¹ * k)) := by group
  change φ (ρ g (ρ k x)) = φ (ρ g x)
  rw [← Module.End.mul_apply (ρ g), ← map_mul, h_word, map_mul, Module.End.mul_apply, hφ _ hu,
    map_mul, Module.End.mul_apply, h_fix]

/-- The mean over `H` lies in `levelSpace ρ H`, the space of `H`-fixed vectors. -/
lemma compactMean_mem_levelSpace (x : V) : compactMean ρ H x ∈ levelSpace ρ H :=
  mem_levelSpace.2 fun k ↦ by rw [apply_compactMean k.2, MonoidHom.one_apply, one_smul]

@[simp] lemma compactMean_eq_self (x : V) (hx : x ∈ levelSpace ρ H 1) : compactMean ρ H x = x :=
  map_compactMean_of_const LinearMap.id fun k hk ↦ by
    simpa using mem_levelSpace.1 hx ⟨k, hk⟩

/-- For `ρ` smooth with invariant scalar product `B`, the mean of `ρ` over a compact subgroup `H`
is self-adjoint for `B`: it is the orthogonal projection onto the `H`-fixed vectors. -/
lemma IsUnitary.compactMean_adjoint {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (x y : V) :
    B (compactMean ρ H x) y = B x (compactMean ρ H y) := by
  have h_right : B (compactMean ρ H x) (compactMean ρ H y) = B (compactMean ρ H x) y :=
    map_compactMean_of_const (B (compactMean ρ H x)) fun h hh ↦ by
      have h_inv := hB.map_map_eq h (compactMean ρ H x) y
      rwa [apply_compactMean hh] at h_inv
  have h_left : B (compactMean ρ H x) (compactMean ρ H y) = B x (compactMean ρ H y) :=
    map_compactMean_of_const (B.flip (compactMean ρ H y)) fun h hh ↦ by
      have h_inv := hB.map_map_eq h x (compactMean ρ H y)
      rwa [apply_compactMean hh] at h_inv
  exact h_right.symm.trans h_left

end New

end CompactMean

/-!
## Sums over coset representatives
-/

/-- A sum over coset representatives of `G ⧸ H` of a right `H`-invariant function does not
change under left translation. -/
lemma New.sum_mul_out {G B : Type*} [Group G] [AddCommMonoid B] (H : Subgroup G) [Fintype (G ⧸ H)]
    (f : G → B) (hf : ∀ᵉ (x : G) (y ∈ H), f (x * y) = f x) (a : G) :
    ∑ q : G ⧸ H, f (a * q.out) = ∑ q : G ⧸ H, f q.out := by
  rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype]
  exact New.cosetIntegral_translate (K := H) (φ := f) (fun x y ↦ hf x y y.2) a

/-!
## Commutation, integrality and a bound for class sums
-/

namespace New

open HasFiniteType Finset Nat

variable {G G' W W' : Type*} [Group G] [Group G'] {Γ K : Subgroup G} {Γ' K' : Subgroup G'}
  [AddCommGroup W] [Module ℚ W] [TopologicalSpace G] [TopologicalSpace G'] [HasFiniteType Γ K]
  [HasFiniteType Γ' K'] {A : Type*} [Ring A] [Algebra ℚ A]

/-- Class sums over `Γ \ G / K` and over `Γ' \ G' / K'` commute. -/
lemma classSum_comm (f : G → G' → W) :
    classSum Γ K (fun g : G ↦ classSum Γ' K' (f g)) =
      classSum Γ' K' fun g' : G' ↦ classSum Γ K fun g : G ↦ f g g' := by
  simp only [classSum_eq_sum, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun d _ ↦ sum_congr rfl fun c _ ↦ smul_comm _ _ _

lemma mul_classSum (a : A) (f : G → A) :
    a * classSum Γ K f = classSum Γ K fun g : G ↦ a * f g := by
  rw [classSum_eq_sum, classSum_eq_sum, mul_sum]
  exact sum_congr rfl fun c _ ↦ mul_smul_comm _ _ _

@[simp] lemma classSum_mul (a : A) (f : G → A) :
    classSum Γ K f * a = classSum Γ K fun g : G ↦ f g * a := by
  rw [classSum_eq_sum, classSum_eq_sum, sum_mul]
  exact sum_congr rfl fun c _ ↦ smul_mul_assoc _ _ _

/-- Integrality of class sums: if the order of every stabiliser divides `M` and `f` takes values in
the additive submonoid `p`, then `M` times the class sum of `f` lies in `p`. -/
lemma smul_classSum_mem {S : Type*} [SetLike S W] [AddSubmonoidClass S W] (p : S) {M : ℕ}
    (hM : ∀ g : G, Nat.card (classAut Γ K g) ∣ M) {f : G → W} (hf : ∀ g : G, f g ∈ p) :
    M • classSum Γ K f ∈ p := by
  rw [classSum_eq_sum, smul_sum]
  refine sum_mem fun c _ ↦ ?_
  obtain ⟨m, hm⟩ := hM c.out
  have h_ne : (Nat.card (classAut Γ K c.out) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h_term : M • (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ • f c.out = m • f c.out := by
    rw [← cast_smul_eq_nsmul ℚ M, ← cast_smul_eq_nsmul ℚ m, smul_smul, hm, Nat.cast_mul,
      mul_right_comm, mul_inv_cancel₀ h_ne, one_mul]
  rw [h_term]
  exact nsmul_mem (hf _) _

/-- If the real function `f` is bounded above by `C ≥ 0`, its class sum is at most the number of
classes times `C`, since every weight is at most `1`. -/
lemma classSum_le_card_mul {f : G → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ g : G, f g ≤ C) :
    classSum Γ K f ≤ Nat.card (DoubleCosets Γ K) * C := by
  have h_term (c : DoubleCoset.Quotient (Γ : Set G) K) :
      (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ • f c.out ≤ C := by
    rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
    have h_w : (Nat.card (classAut Γ K c.out) : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one _
    calc _ ≤ (Nat.card (classAut Γ K c.out) : ℝ)⁻¹ * C :=
          mul_le_mul_of_nonneg_left (hf _) (by positivity)
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right h_w hC
      _ = C := one_mul C
  rw [classSum_eq_sum, Nat.card_eq_fintype_card (α := DoubleCosets Γ K), ← Finset.card_univ,
    ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun c _ ↦ h_term c

/-- If `√(f g) ≤ M` for every `g`, the class sum of the real function `f` is at most the number of
classes times `M ^ 2`. -/
lemma classSum_le_card_mul_sq {f : G → ℝ} {M : ℝ} (h_sqrt : ∀ g : G, √(f g) ≤ M) :
    classSum Γ K f ≤ Nat.card (DoubleCosets Γ K) * M ^ 2 :=
  classSum_le_card_mul (sq_nonneg M) fun g ↦ (Real.sqrt_le_iff.1 (h_sqrt g)).2

end New

end
