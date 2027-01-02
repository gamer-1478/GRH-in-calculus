import Lib.Adelic.Adeles.StrongApproximation
import Lib.General.Groups.ProfiniteCharacters
import Lib.General.Measure.HaarModulus

/-!
# Ideles as coordinate vectors; divisors, the class group and finite index

Model. A finite idele is a vector `(a_v)` of non-zero `v`-adic numbers with `a_v` a unit for almost
every prime `v`. A neighbourhood of `1` is a congruence condition `a ≡ 1 (mod N)`. The divisor of
`a` is the vector of integers `ord_v a_v`, that is the fractional ideal `∏ v ^ (ord_v a_v)`, and the
class group is fractional ideals modulo principal ones. An open subgroup containing the totally
positive numbers has finite index because every idele class is described by three finite data:
signs, a unit idele modulo a congruence, and an ideal class.
-/

noncomputable section

section Ideles

open IsDedekindDomain Set Units FiniteAdeleRing Filter Topology

namespace New

variable {K : Type*} [Field K] [NumberField K]

/-! ### Principal, local and unit ideles -/

/-- A number `x ≠ 0` as the constant vector of its images. -/
abbrev principalIdele : Kˣ →* (𝔸f K)ˣ := map (algebraMap K (𝔸f K)).toMonoidHom

variable (S : Set (FinPlace K)) (a : (𝔸f K)ˣ) (v : FinPlace K)

/-- The idele with coordinate `x` at `v` and `1` elsewhere. -/
def locIdele : (LocField v)ˣ →* (𝔸f K)ˣ := unitsMapNonUnital (singleAdele v)

/-- A finite idele with coordinate `1` at every infinite place. -/
abbrev finIdeleIncl : (𝔸f K)ˣ →* (𝔸 K)ˣ :=
  map (MonoidHom.inr (NumberField.InfinitePlace K → ℂ) (𝔸f K))

/-- `x ∈ K_vˣ` as an idele with infinite coordinates: `x` at `v`, `1` at all other places. -/
def locFullIdele : (LocField v)ˣ →* (𝔸 K)ˣ := finIdeleIncl.comp (unitsMapNonUnital (singleAdele v))

/-- The coordinate at `v`. -/
def ideleAt : (𝔸f K)ˣ →* (LocField v)ˣ := map (evalAt v).toMonoidHom

/-- The ideles whose coordinates outside `S` are units. -/
def idelesUnitOff : Subgroup (𝔸f K)ˣ where
  carrier := {a | ∀ v : FinPlace K, v ∉ S → Valued.v (a.val v) = 1}
  one_mem' v _ := by
    show Valued.v (1 : LocField v) = 1
    exact map_one _
  mul_mem' {a b} ha hb v hv := by
    show Valued.v (a.val v * b.val v) = 1
    rw [map_mul, ha v hv, hb v hv, one_mul]
  inv_mem' {a} ha v hv := by
    show Valued.v ((a⁻¹).val v) = 1
    rw [(idele_inv_apply_and_ne_zero a v).1, map_inv₀, ha v hv, inv_one]

@[simp]
lemma locIdele_apply_self (x : (LocField v)ˣ) : (locIdele v x).val v = x := by
  change 1 + singleAdele v ((x : LocField v) - 1) v = x
  rw [singleAdele_same, add_sub_cancel]

@[simp]
lemma ideleAt_locIdele (x : (LocField v)ˣ) : ideleAt v (locIdele v x) = x :=
  Units.ext (locIdele_apply_self v x)

@[fun_prop]
lemma continuous_ideleAt : Continuous (ideleAt v) :=
  Continuous.units_map _ (continuous_evalAt v)

/-! ### Coordinates -/

/-- A coordinate which is integral together with its inverse is a unit. -/
private lemma valued_coord_eq_one {w : FinPlace K} (h : Valued.v (a.val w) ≤ 1)
    (h_inv : Valued.v ((a⁻¹).val w) ≤ 1) : Valued.v (a.val w) = 1 := by
  refine le_antisymm h (not_lt.mp fun h_lt ↦ ?_)
  have h_prod : a.val w * (a⁻¹).val w = 1 := by
    rw [(idele_inv_apply_and_ne_zero a w).1]
    exact mul_inv_cancel₀ (idele_inv_apply_and_ne_zero a w).2
  have h_small := (mul_le_of_le_one_right zero_le' h_inv).trans_lt h_lt
  rw [← map_mul, h_prod, map_one] at h_small
  exact lt_irrefl _ h_small

/-- A finite idele is a unit at all but finitely many places. -/
lemma finite_setOf_valued_val_ne_one : {v : FinPlace K | Valued.v (a.val v) ≠ 1}.Finite := by
  have h : ∀ᶠ w : FinPlace K in cofinite, Valued.v (a.val w) = 1 := by
    filter_upwards [a.val.2, (a⁻¹).val.2] with w hw hw_inv
    exact valued_coord_eq_one a hw hw_inv
  exact h

/-- The ideles that are units everywhere are the units of the ring of integral adeles. -/
lemma idelesUnitOff_empty : idelesUnitOff ∅ = (Ô K).units := by
  ext a
  change (∀ w : FinPlace K, w ∉ (∅ : Set (FinPlace K)) → Valued.v (a.val w) = 1) ↔
    (a.val ∈ Ô K ∧ (a⁻¹).val ∈ Ô K)
  rw [mem_Ô, mem_Ô]
  refine ⟨fun h ↦ ⟨fun w ↦ (h w (notMem_empty w)).le, fun w ↦ ?_⟩,
    fun h w _ ↦ valued_coord_eq_one a (h.1 w) (h.2 w)⟩
  rw [(idele_inv_apply_and_ne_zero a w).1, map_inv₀, h w (notMem_empty w), inv_one]

lemma isOpen_idelesUnitOff : (idelesUnitOff S).IsOpen := by
  have h_base : IsOpen (idelesUnitOff (K := K) ∅ : Set (𝔸f K)ˣ) := by
    rw [idelesUnitOff_empty]
    exact Submonoid.isOpen_units isOpen_Ô
  refine Subgroup.isOpen_mono (H₁ := idelesUnitOff ∅) (fun a ha w _ ↦ ?_) h_base
  exact ha w (notMem_empty w)

variable {S a v} {w : FinPlace K}

@[simp]
lemma locIdele_apply_of_ne (h_ne : w ≠ v) (x : (LocField v)ˣ) : (locIdele v x).val w = 1 := by
  change 1 + singleAdele v ((x : LocField v) - 1) w = 1
  rw [singleAdele_of_ne h_ne, add_zero]

@[simp]
lemma ideleAt_locIdele_of_ne (h_ne : w ≠ v) (x : (LocField v)ˣ) : ideleAt w (locIdele v x) = 1 :=
  Units.ext (locIdele_apply_of_ne h_ne x)

@[simp]
lemma mem_idelesUnitOff :
    a ∈ idelesUnitOff S ↔ ∀ v : FinPlace K, v ∉ S → Valued.v (a.val v) = 1 := Iff.rfl

lemma idelesUnitOff_mono {T : Set (FinPlace K)} (h_sub : S ⊆ T) :
    idelesUnitOff S ≤ idelesUnitOff T :=
  fun _ ha w hw ↦ ha w fun h ↦ hw (h_sub h)

lemma isCompact_idelesUnitOff_empty : IsCompact (idelesUnitOff (K := K) ∅ : Set (𝔸f K)ˣ) := by
  rw [idelesUnitOff_empty]
  exact (Ô K).units_isCompact isCompact_Ô

/-- The principal idele of `x` is a unit outside `S` exactly when `x` is an `S`-unit. -/
lemma principalIdele_mem_idelesUnitOff {x : Kˣ} :
    principalIdele x ∈ idelesUnitOff S ↔ x ∈ S.unit K := by
  refine forall₂_congr fun w _ ↦ ?_
  rw [← v_algebraMap_eq_valuation]
  rfl

/-! ### Congruence neighbourhoods of `1` -/

private lemma val_mem_Ô_of_unit (ha : a ∈ idelesUnitOff (K := K) ∅) : a.val ∈ Ô K :=
  mem_Ô.mpr fun w ↦ (ha w (notMem_empty w)).le

/-- If `a = 1 + N y` then `a⁻¹ = 1 - N a⁻¹ y`. -/
private lemma inv_val_of_congr {N : ℕ} {y : 𝔸f K} (h : a.val = 1 + (N : 𝔸f K) * y) :
    (a⁻¹).val = 1 + (N : 𝔸f K) * -((a⁻¹).val * y) := by
  have h1 : (a⁻¹).val * a.val = 1 := a.inv_mul
  rw [h] at h1
  linear_combination h1

/-- Every neighbourhood of `1` contains all everywhere-unit ideles `≡ 1 (mod N)` for some
`N ≠ 0`. -/
lemma exists_congruence_subset {U : Set (𝔸f K)ˣ} (hU : IsOpen U) (h_one : 1 ∈ U) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ a ∈ idelesUnitOff (K := K) ∅,
      ∀ y ∈ Ô K, a.val = 1 + (N : 𝔸f K) * y → a ∈ U := by
  obtain ⟨V, hV, rfl⟩ := (Units.isInducing_embedProduct (M := 𝔸f K)).isOpen_iff.mp hU
  have hV_one : V ∈ 𝓝 (1 : 𝔸f K × (𝔸f K)ᵐᵒᵖ) := by
    refine hV.mem_nhds ?_
    rw [← map_one (Units.embedProduct (𝔸f K))]
    exact h_one
  let φ : 𝔸f K × 𝔸f K → 𝔸f K × (𝔸f K)ᵐᵒᵖ := fun p ↦ (1 + p.1, MulOpposite.op (1 + p.2))
  have hφ : Continuous φ := (continuous_const.add continuous_fst).prodMk
    (MulOpposite.continuous_op.comp (continuous_const.add continuous_snd))
  have hW : φ ⁻¹' V ∈ 𝓝 ((0 : 𝔸f K), (0 : 𝔸f K)) := by
    refine hφ.continuousAt.preimage_mem_nhds ?_
    simpa [φ, Prod.one_eq_mk] using hV_one
  obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨N, hN, h⟩ := exists_natCast_mul_mem_of_mem_nhds (Filter.inter_mem hW₁ hW₂)
  refine ⟨N, hN, fun a ha y hy h_eq ↦ ?_⟩
  have hy' : -((a⁻¹).val * y) ∈ Ô K :=
    neg_mem (mul_mem (val_mem_Ô_of_unit (inv_mem ha)) hy)
  have h_mem : φ ((N : 𝔸f K) * y, (N : 𝔸f K) * -((a⁻¹).val * y)) ∈ V :=
    hsub ⟨(h y hy).1, (h _ hy').2⟩
  change (a.val, MulOpposite.op (a⁻¹).val) ∈ V
  rw [inv_val_of_congr h_eq, h_eq]
  exact h_mem

/-- A unit idele which is `1` at the primes dividing `N` is `≡ 1 (mod N)`. -/
private lemma exists_eq_one_add_mul {N : ℕ} (hN : N ≠ 0) (ha : a ∈ idelesUnitOff (K := K) ∅)
    (h_one : ∀ w : FinPlace K, (N : NumberField.RingOfIntegers K) ∈ w.asIdeal → a.val w = 1) :
    ∃ y ∈ Ô K, a.val = 1 + (N : 𝔸f K) * y := by
  obtain ⟨u, hu⟩ := isUnit_natCast_finAdele (E := K) hN
  set y : 𝔸f K := (u⁻¹).val * (a.val - 1) with hy
  have h_mul : (N : 𝔸f K) * y = a.val - 1 := by rw [hy, ← hu, Units.mul_inv_cancel_left]
  refine ⟨y, mem_Ô.mpr fun w ↦ ?_, by rw [h_mul]; ring⟩
  have h_at : (N : LocField w) * y w = a.val w - 1 := congrArg (fun z : 𝔸f K ↦ z w) h_mul
  by_cases hw : (N : NumberField.RingOfIntegers K) ∈ w.asIdeal
  · rw [h_one w hw, sub_self] at h_at
    have h0 : y w = 0 := (mul_eq_zero.mp h_at).resolve_left (Nat.cast_ne_zero.mpr hN)
    rw [h0, map_zero]
    exact zero_le'
  · have h_unit : Valued.v (N : LocField w) = 1 := by
      simpa using v_algebraMap_eq_one (K := K) (w := w) hw
    have h_le : Valued.v (a.val w - 1) ≤ 1 :=
      Valuation.map_sub_le Valued.v (ha w (notMem_empty w)).le (map_one _).le
    rwa [← h_at, map_mul, h_unit, one_mul] at h_le

/-- For an open neighbourhood `U` of `1` there is a finite set `T` of places such that a unit
everywhere outside `U` has a coordinate `≠ 1` in `T`: take the primes dividing the modulus of a
congruence neighbourhood inside `U`. -/
lemma exists_finset_cover_mulSupport_ideleAt {U : Set (𝔸f K)ˣ} (hU : IsOpen U) (h_one : 1 ∈ U) :
    ∃ T : Finset (FinPlace K),
      (idelesUnitOff ∅).carrier \ U ⊆ ⋃ v ∈ T, (ideleAt v).ker.carrierᶜ := by
  obtain ⟨N, hN, hsub⟩ := exists_congruence_subset hU h_one
  have : NeZero N := ⟨hN⟩
  refine ⟨(finite_natCast_mem (K := K) N).toFinset, fun a ⟨ha, haU⟩ ↦ ?_⟩
  by_contra h
  simp only [Set.mem_iUnion, not_exists] at h
  have ha' : a ∈ idelesUnitOff (K := K) ∅ := ha
  obtain ⟨y, hy, h_eq⟩ := exists_eq_one_add_mul hN ha' fun w hw ↦ by
    have h_ker : a ∈ (ideleAt w).ker :=
      not_not.mp (h w ((finite_natCast_mem (K := K) N).mem_toFinset.mpr hw))
    exact congrArg Units.val (MonoidHom.mem_ker.mp h_ker)
  exact haU (hsub a ha' y hy h_eq)

/-- A closed subgroup contains `a` as soon as it contains every one-coordinate part of `a`: the
partial products of these parts converge to `a`. -/
lemma mem_of_locIdele_mem {H : Subgroup (𝔸f K)ˣ} (hH : IsClosed H.carrier)
    (ha : ∀ v : FinPlace K, locIdele v (ideleAt v a) ∈ H) : a ∈ H := by
  classical
  let b (S : Finset (FinPlace K)) : (𝔸f K)ˣ := ∏ v ∈ S, locIdele v (ideleAt v a)
  have hb (S : Finset (FinPlace K)) (w : FinPlace K) :
      ideleAt w (b S) = if w ∈ S then ideleAt w a else 1 := by
    simp only [b, map_prod]
    split_ifs with hw
    · rw [Finset.prod_eq_single w (fun v _ hv ↦ ideleAt_locIdele_of_ne hv.symm _)
        (fun h ↦ absurd hw h), ideleAt_locIdele]
    · exact Finset.prod_eq_one fun v hv ↦
        ideleAt_locIdele_of_ne (fun h : w = v ↦ hw (h ▸ hv)) _
  have h_quot : Tendsto (fun S ↦ a⁻¹ * b S) atTop (𝓝 1) := by
    refine tendsto_nhds.mpr fun U hU h1 ↦ ?_
    obtain ⟨T, hT⟩ := exists_finset_cover_mulSupport_ideleAt hU h1
    filter_upwards [eventually_ge_atTop (T ∪ (finite_setOf_valued_val_ne_one a).toFinset)]
      with S hS
    by_contra h_out
    have h_at (w : FinPlace K) : ideleAt w (a⁻¹ * b S) =
        (ideleAt w a)⁻¹ * if w ∈ S then ideleAt w a else 1 := by
      rw [map_mul, map_inv, hb]
    have h_unit : a⁻¹ * b S ∈ idelesUnitOff (K := K) ∅ := by
      intro w _
      change Valued.v ((ideleAt w (a⁻¹ * b S)).val) = 1
      rw [h_at]
      split_ifs with hw
      · rw [inv_mul_cancel, Units.val_one, map_one]
      · have h1w : Valued.v (a.val w) = 1 := by
          by_contra hne
          exact hw (hS (Finset.mem_union_right _
            ((finite_setOf_valued_val_ne_one a).mem_toFinset.mpr hne)))
        rw [mul_one, Units.val_inv_eq_inv_val, map_inv₀]
        change (Valued.v (a.val w))⁻¹ = 1
        rw [h1w, inv_one]
    obtain ⟨v, hv, hne⟩ := Set.mem_iUnion₂.mp (hT ⟨h_unit, h_out⟩)
    refine hne (MonoidHom.mem_ker.mpr ?_)
    rw [h_at, if_pos (hS (Finset.mem_union_left _ hv)), inv_mul_cancel]
  have h_lim : Tendsto b atTop (𝓝 a) := by
    have h := h_quot.const_mul a
    simpa only [mul_inv_cancel_left, mul_one] using h
  exact hH.mem_of_tendsto h_lim (Eventually.of_forall fun S ↦ H.prod_mem fun v _ ↦ ha v)

/-- A unit of the integers at `v`, placed at `v`, is a unit outside any `S`. -/
lemma locIdele_mem_idelesUnitOff {x : (LocField v)ˣ} (hx_unit : Valued.v x.val = 1)
    {S : Set (FinPlace K)} : locIdele v x ∈ idelesUnitOff S := by
  intro w _
  by_cases h : w = v
  · subst h
    rwa [locIdele_apply_self]
  · rw [locIdele_apply_of_ne h, map_one]

/-- A homomorphism with open kernel is trivial on the local units at almost all places. -/
lemma eventually_unramified {C : Type*} [CommGroup C] (ψ : (𝔸f K)ˣ →* C) (h_open : ψ.ker.IsOpen) :
    ∀ᶠ v : FinPlace K in Filter.cofinite,
      ∀ x : (LocField v)ˣ, Valued.v x.val = 1 → ψ (locIdele v x) = 1 := by
  obtain ⟨T, hT⟩ := exists_finset_cover_mulSupport_ideleAt h_open ψ.ker.one_mem
  refine T.finite_toSet.compl_mem_cofinite.mono fun v hv x hx ↦ ?_
  by_contra h_ne
  have h_out : locIdele v x ∉ (ψ.ker : Set (𝔸f K)ˣ) := h_ne
  obtain ⟨w, hw, hne⟩ := Set.mem_iUnion₂.mp (hT ⟨locIdele_mem_idelesUnitOff hx, h_out⟩)
  have h_wv : w ≠ v := fun h ↦ hv (h ▸ hw)
  exact hne (MonoidHom.mem_ker.mpr (ideleAt_locIdele_of_ne h_wv x))

/-! ### Totally positive elements -/

/-- An element `x` of `K` is totally positive if `φ x > 0` for every embedding `φ : K → ℝ`. -/
def IsTotallyPositive (x : K) : Prop := ∀ φ : K →+* ℝ, 0 < φ x

end New

end Ideles

/-!
## Divisors and ideal classes
-/

section IdeleClasses

open NumberField IsDedekindDomain FractionalIdeal WithZero Subgroup ClassGroup HeightOneSpectrum
  Function Units FiniteAdeleRing Valued Filter Topology

namespace New

variable {K : Type*} [Field K] [NumberField K] {R S : Set (FinPlace K)}

/-- Two non-zero fractional ideals with the same exponent at every prime are equal. -/
@[ext]
lemma fractionalIdeal_count_ext {I J : (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ}
    (h_count : ∀ v : FinPlace K, count K v I.val = count K v J) :
    I = J := by
  apply Units.ext
  rw [← finprod_heightOneSpectrum_factorization' K I.ne_zero,
    ← finprod_heightOneSpectrum_factorization' K J.ne_zero]
  exact finprod_congr fun v ↦ by rw [h_count]

/-- The divisor map `a ↦ ∏ w ^ (ord_w a)`: (a) integrality at `w` is `ord_w ≥ 0`, (b) its kernel is
the everywhere-unit ideles, (c) a uniformiser at `w` goes to `w`, (d) `x ∈ Kˣ` goes to `(x)`. -/
lemma exists_idele_divisor_hom :
    ∃ d : (𝔸f K)ˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ,
      -- (a)
      (∀ (a : (𝔸f K)ˣ) (w : FinPlace K), v (a.val w) ≤ 1 ↔ 0 ≤ count K w (d a).val) ∧
      -- (b)
      d.ker = idelesUnitOff ∅ ∧
      -- (c)
      (∀ w : FinPlace K, d (locIdele w (uniformizer w)) =
        FractionalIdeal.mk0 K ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) ∧
      -- (d)
      ∀ x : Kˣ, d (principalIdele x) = toPrincipalIdeal (𝓞 K) K x := by
  classical
  have h_ne (a : (𝔸f K)ˣ) (w : FinPlace K) : v (a.val w) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (idele_inv_apply_and_ne_zero a w).2
  -- the exponent vector of `a`
  let ord (a : (𝔸f K)ˣ) (w : FinPlace K) : ℤ := -log (v (a.val w))
  have h_fin (a : (𝔸f K)ˣ) : ∀ᶠ w : FinPlace K in cofinite, ord a w = 0 := by
    have h : ∀ᶠ w : FinPlace K in cofinite, v (a.val w) = 1 := finite_setOf_valued_val_ne_one a
    exact h.mono fun w hw ↦ by simp only [ord, hw, log_one, neg_zero]
  let P (a : (𝔸f K)ˣ) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ∏ᶠ w : FinPlace K, (w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ ord a w
  have hP (a : (𝔸f K)ˣ) : P a ≠ 0 :=
    finprod_induction (· ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero)
      fun w ↦ zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot)
  have h_count (a : (𝔸f K)ˣ) (w : FinPlace K) : count K w (P a) = ord a w :=
    count_finprod K w (ord a) (h_fin a)
  have h_add (a b : (𝔸f K)ˣ) (w : FinPlace K) : ord (a * b) w = ord a w + ord b w := by
    have h : v ((a * b).val w) = v (a.val w) * v (b.val w) := by
      rw [← map_mul]
      rfl
    simp only [ord, h, log_mul (h_ne a w) (h_ne b w), neg_add]
  have h_mul (a b : (𝔸f K)ˣ) :
      Units.mk0 (P (a * b)) (hP _) = Units.mk0 (P a) (hP a) * Units.mk0 (P b) (hP b) := by
    refine fractionalIdeal_count_ext fun w ↦ ?_
    rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0, count_mul K w (hP a) (hP b),
      h_count, h_count, h_count, h_add]
  let d : (𝔸f K)ˣ →* (FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ :=
    MonoidHom.mk' (fun a ↦ Units.mk0 (P a) (hP a)) h_mul
  have hd (a : (𝔸f K)ˣ) (w : FinPlace K) : count K w (d a).val = ord a w := h_count a w
  -- orders of integers are exponents in their principal ideals
  have h_int (w : FinPlace K) (a : 𝓞 K) (ha : a ≠ 0) :
      count K w (spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K a)) =
        -log (w.valuation K (algebraMap (𝓞 K) K a)) := by
    have hI : (Ideal.span {a} : Ideal (𝓞 K)) ≠ 0 := by
      simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using ha
    rw [← coeIdeal_span_singleton, count_coe K w hI, valuation_of_algebraMap,
      intValuation_if_neg w ha, log_exp, neg_neg]
  have h_princ (w : FinPlace K) (x : K) (hx : x ≠ 0) :
      count K w (spanSingleton (nonZeroDivisors (𝓞 K)) x) = -log (w.valuation K x) := by
    obtain ⟨a, b, hb, h_div⟩ := IsFractionRing.div_surjective (𝓞 K) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : algebraMap (𝓞 K) K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hb0
    have h_prod : x * algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K a := by
      rw [← h_div, div_mul_cancel₀ _ hbK]
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at h_prod
      exact mul_ne_zero hx hbK h_prod
    have h1 := count_mul K w (spanSingleton_ne_zero_iff.mpr hx)
      (spanSingleton_ne_zero_iff.mpr hbK)
    rw [spanSingleton_mul_spanSingleton, h_prod, h_int w a ha0, h_int w b hb0] at h1
    have h2 := congrArg (fun z ↦ log (w.valuation K z)) h_prod
    simp only [map_mul] at h2
    rw [log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hbK)] at h2
    omega
  refine ⟨d, fun a w ↦ ?_, ?_, fun p ↦ ?_, fun x ↦ ?_⟩
  · rw [hd]
    have h_log (t : WithZero (Multiplicative ℤ)) (ht : t ≠ 0) : t ≤ 1 ↔ 0 ≤ -log t := by
      conv_lhs => rw [← exp_log ht, ← exp_zero]
      rw [exp_le_exp]
      omega
    exact h_log _ (h_ne a w)
  · ext a
    rw [MonoidHom.mem_ker]
    refine ⟨fun h w _ ↦ ?_, fun h ↦ fractionalIdeal_count_ext fun w ↦ ?_⟩
    · have h0 := hd a w
      rw [h, Units.val_one, count_one] at h0
      have h_log : log (v (a.val w)) = 0 := by simp only [ord] at h0; omega
      rw [← exp_log (h_ne a w), h_log, exp_zero]
    · rw [hd, Units.val_one, count_one]
      simp only [ord, h w (Set.notMem_empty w), log_one, neg_zero]
  · refine fractionalIdeal_count_ext fun w ↦ ?_
    rw [hd, FractionalIdeal.coe_mk0, count_maximal K w p]
    change -log (v ((locIdele p (uniformizer p)).val w)) = _
    split_ifs with h
    · subst h
      rw [locIdele_apply_self, v_uniformizer, log_exp, neg_neg]
    · rw [locIdele_apply_of_ne (Ne.symm h), map_one, log_one, neg_zero]
  · refine fractionalIdeal_count_ext fun w ↦ ?_
    rw [hd, coe_toPrincipalIdeal, h_princ w x x.ne_zero, ← v_algebraMap_eq_valuation]
    rfl

/-- There is a homomorphism from the finite ideles to the class group whose kernel is generated by
the principal ideles and the everywhere-unit ideles. -/
lemma exists_idele_classGroup_hom :
    ∃ c : (𝔸f K)ˣ →* ClassGroup (𝓞 K), c.ker = principalIdele.range ⊔ idelesUnitOff ∅ := by
  obtain ⟨d, -, h_ker, -, h_prin⟩ := exists_idele_divisor_hom (K := K)
  refine ⟨(ClassGroup.mk K).comp d, ?_⟩
  ext a
  have h_class : ClassGroup.mk K (d a) = 1 ↔ d a ∈ (toPrincipalIdeal (𝓞 K) K).range := by
    rw [← (ClassGroup.equiv K).map_eq_one_iff, ClassGroup.equiv_mk, canonicalEquiv_self]
    simp [QuotientGroup.eq_one_iff]
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, h_class, mem_sup]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨principalIdele x, ⟨x, rfl⟩, (principalIdele x)⁻¹ * a, ?_, mul_inv_cancel_left _ _⟩
    rw [← h_ker, MonoidHom.mem_ker, map_mul, map_inv, h_prin, hx, inv_mul_cancel]
  · rintro ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩
    refine ⟨x, ?_⟩
    rw [← h_ker, MonoidHom.mem_ker] at hu
    rw [map_mul, hu, mul_one, h_prin]

/-- The class number power of an idele is principal times an everywhere-unit. -/
lemma pow_classNumber_mem_principal_sup (a : (𝔸f K)ˣ) :
    a ^ classNumber K ∈ principalIdele.range ⊔ idelesUnitOff ∅ := by
  obtain ⟨c, hc⟩ := exists_idele_classGroup_hom (K := K)
  have h : c (a ^ classNumber K) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one
  rwa [← hc, MonoidHom.mem_ker]

/-- A principal idele times a unit outside `S` has, outside `S`, the valuations of an element of
`Kˣ`. -/
lemma exists_valuation_eq_of_mem_sup {a : (𝔸f K)ˣ}
    (ha : a ∈ principalIdele.range ⊔ idelesUnitOff S) :
    ∃ x : Kˣ, ∀ w : FinPlace K, w ∉ S → w.valuation K x.val = v (a.val w) := by
  obtain ⟨p, ⟨x, rfl⟩, u, hu, h_eq⟩ := mem_sup.mp ha
  refine ⟨x, fun w hw ↦ ?_⟩
  have h_at : a.val w = algebraMap K (LocField w) x.val * u.val w := by
    rw [← h_eq]
    rfl
  rw [h_at, map_mul, hu w hw, mul_one, v_algebraMap_eq_valuation]

/-- For finite `R`, `R'` there is a finite `T ⊇ R`, meeting `R'` only inside `R`, such that every
idele is principal times a unit outside `T`. -/
lemma exists_sup_idelesUnitOff_eq_top (hR : R.Finite) (R' : Set (FinPlace K)) (hR' : R'.Finite) :
    ∃ T : Set (FinPlace K), T.Finite ∧ R ⊆ T ∧ (∀ v ∈ R', v ∈ T → v ∈ R) ∧
      principalIdele.range ⊔ idelesUnitOff T = ⊤ := by
  obtain ⟨c, hc⟩ := exists_idele_classGroup_hom (K := K)
  -- one idele for each ideal class that occurs
  let r : ClassGroup (𝓞 K) → (𝔸f K)ˣ := invFun c
  -- a number with the same valuations as `r y` on `R'`: a congruence condition
  have h_approx (y : ClassGroup (𝓞 K)) :
      ∃ x : Kˣ, ∀ w ∈ R', w.valuation K x.val = v ((r y).val w) := by
    let O : Set (𝔸f K) := {z | z ≠ 0} ∩ ⋂ w ∈ R',
      (fun z : 𝔸f K ↦ evalAt w z - (r y).val w) ⁻¹' {t | v t < v ((r y).val w)}
    have hO : IsOpen O := isOpen_ne.inter <| hR'.isOpen_biInter fun w _ ↦
      (isOpen_v_lt w _).preimage ((continuous_evalAt w).sub continuous_const)
    have h_mem : (r y).val ∈ O := by
      refine ⟨(r y).ne_zero, Set.mem_iInter₂.mpr fun w _ ↦ ?_⟩
      change v ((r y).val w - (r y).val w) < v ((r y).val w)
      rw [sub_self, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (idele_inv_apply_and_ne_zero (r y) w).2)
    obtain ⟨x, hx0, hx⟩ := denseRange_algebraMap_finAdele.exists_mem_open hO ⟨_, h_mem⟩
    have hx_ne : x ≠ 0 := by
      rintro rfl
      exact hx0 (map_zero (algebraMap K (𝔸f K)))
    refine ⟨Units.mk0 x hx_ne, fun w hw ↦ ?_⟩
    rw [Units.val_mk0, ← v_algebraMap_eq_valuation]
    exact Valuation.map_eq_of_sub_lt v (Set.mem_iInter₂.mp hx w hw)
  choose x hx using h_approx
  let q (y : ClassGroup (𝓞 K)) : (𝔸f K)ˣ := (principalIdele (x y))⁻¹ * r y
  let T : Set (FinPlace K) := R ∪ ⋃ y, {w | v ((q y).val w) ≠ 1}
  refine ⟨T, hR.union (Set.finite_iUnion fun y ↦ finite_setOf_valued_val_ne_one (q y)),
    Set.subset_union_left, fun w hw hwT ↦ ?_, eq_top_iff.mpr fun a _ ↦ ?_⟩
  · rcases hwT with h | h
    · exact h
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp h
    refine absurd ?_ hy
    have h_at : (q y).val w = (algebraMap K (LocField w) (x y).val)⁻¹ * (r y).val w := by
      have h_inv : ((principalIdele (x y))⁻¹).val w =
          (algebraMap K (LocField w) (x y).val)⁻¹ :=
        (idele_inv_apply_and_ne_zero (principalIdele (x y)) w).1
      rw [← h_inv]
      rfl
    rw [h_at, map_mul, map_inv₀, v_algebraMap_eq_valuation, hx y w hw]
    exact inv_mul_cancel₀ ((Valuation.ne_zero_iff _).mpr (idele_inv_apply_and_ne_zero (r y) w).2)
  · have hr : c (r (c a)) = c a := invFun_eq ⟨a, rfl⟩
    have h1 : a / r (c a) ∈ principalIdele.range ⊔ idelesUnitOff ∅ := by
      rw [← hc, MonoidHom.mem_ker, map_div, hr, div_self']
    have h_q : q (c a) ∈ idelesUnitOff T := fun w hw ↦ by
      by_contra h
      exact hw (Or.inr (Set.mem_iUnion.mpr ⟨c a, h⟩))
    have h2 : a = a / r (c a) * (principalIdele (x (c a)) * q (c a)) := by
      rw [mul_inv_cancel_left, div_mul_cancel]
    rw [h2]
    exact mul_mem (sup_le_sup_left (idelesUnitOff_mono (Set.empty_subset T)) _ h1)
      (mul_mem (mem_sup_left ⟨_, rfl⟩) (mem_sup_right h_q))

/-- Every finite `R` lies in a finite `S` with every idele principal times a unit outside `S`. -/
lemma exists_superset_sup_idelesUnitOff_eq_top (hR : R.Finite) :
    ∃ S : Set (FinPlace K), S.Finite ∧ R ⊆ S ∧ principalIdele.range ⊔ idelesUnitOff S = ⊤ :=
  let ⟨S, hS, hRS, _, h_sup⟩ := exists_sup_idelesUnitOff_eq_top hR ∅ Set.finite_empty
  ⟨S, hS, hRS, h_sup⟩

/-- An open subgroup containing the totally positive principal ideles has finite index: the
quotient is covered by (signs) × (unit ideles modulo a congruence) × (ideal classes). -/
lemma finiteIndex_idele_subgroup_of_isOpen (H : Subgroup (𝔸f K)ˣ) (h_open : H.IsOpen)
    (h_pos : ∀ x : Kˣ, IsTotallyPositive x.val → principalIdele x ∈ H) : H.FiniteIndex := by
  classical
  obtain ⟨c, hc⟩ := exists_idele_classGroup_hom (K := K)
  let N : Subgroup Kˣ := H.comap principalIdele
  -- signs
  have h_signs : Finite (Kˣ ⧸ N) := by
    let f (x : Kˣ) (φ : K →+* ℝ) : Bool := decide (0 < φ x.val)
    refine Finite.of_injective (fun q : Kˣ ⧸ N ↦ f q.out) fun q q' h ↦ ?_
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    refine QuotientGroup.eq.mpr (h_pos _ fun φ ↦ ?_)
    have h0 (z : Kˣ) : φ z.val ≠ 0 := (map_ne_zero φ).mpr z.ne_zero
    have h_iff : 0 < φ q.out.val ↔ 0 < φ q'.out.val := decide_eq_decide.mp (congrFun h φ)
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    rcases (h0 q.out).lt_or_gt with hneg | hp
    · have hneg' : φ q'.out.val < 0 :=
        (h0 q'.out).lt_or_gt.resolve_right fun h' ↦ (h_iff.mpr h').asymm hneg
      exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr hneg) hneg'
    · exact mul_pos (inv_pos.mpr hp) (h_iff.mp hp)
  -- unit ideles modulo `H`
  let U : Subgroup (𝔸f K)ˣ := idelesUnitOff ∅
  have h_units : Finite (U ⧸ H.subgroupOf U) := by
    have : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_idelesUnitOff_empty
    exact quotient_finite_of_isOpen (H.subgroupOf U) (h_open.preimage continuous_subtype_val)
  let r : ClassGroup (𝓞 K) → (𝔸f K)ˣ := invFun c
  let g : (Kˣ ⧸ N) × (U ⧸ H.subgroupOf U) × ClassGroup (𝓞 K) → (𝔸f K)ˣ ⧸ H :=
    fun t ↦ QuotientGroup.mk (principalIdele t.1.out * (t.2.1.out : (𝔸f K)ˣ) * r t.2.2)
  have hg : Surjective g := by
    intro z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    have hr : c (r (c a)) = c a := invFun_eq ⟨a, rfl⟩
    have h1 : a / r (c a) ∈ principalIdele.range ⊔ idelesUnitOff ∅ := by
      rw [← hc, MonoidHom.mem_ker, map_div, hr, div_self']
    obtain ⟨_, ⟨x, rfl⟩, u, hu, h_eq⟩ := mem_sup.mp h1
    have ha : principalIdele x * u * r (c a) = a := by rw [h_eq, div_mul_cancel]
    obtain ⟨x', hx'⟩ : ∃ x' : Kˣ, x' = (QuotientGroup.mk x : Kˣ ⧸ N).out := ⟨_, rfl⟩
    obtain ⟨u', hu'⟩ : ∃ u' : U, u' = (QuotientGroup.mk ⟨u, hu⟩ : U ⧸ H.subgroupOf U).out :=
      ⟨_, rfl⟩
    have h_x : principalIdele (x'⁻¹ * x) ∈ H :=
      QuotientGroup.eq.mp (show (QuotientGroup.mk x' : Kˣ ⧸ N) = QuotientGroup.mk x by
        rw [hx', QuotientGroup.out_eq'])
    have h_u : (u' : (𝔸f K)ˣ)⁻¹ * u ∈ H :=
      QuotientGroup.eq.mp (show (QuotientGroup.mk u' : U ⧸ H.subgroupOf U) =
        QuotientGroup.mk ⟨u, hu⟩ by rw [hu', QuotientGroup.out_eq'])
    refine ⟨(QuotientGroup.mk x, QuotientGroup.mk ⟨u, hu⟩, c a), ?_⟩
    simp only [g, ← hx', ← hu']
    refine QuotientGroup.eq.mpr ?_
    have h_split : principalIdele x * u * r (c a) =
        principalIdele x' * (u' : (𝔸f K)ˣ) * r (c a) *
          (principalIdele (x'⁻¹ * x) * ((u' : (𝔸f K)ˣ)⁻¹ * u)) := by
      conv_lhs => rw [← mul_inv_cancel_left x' x, ← mul_inv_cancel_left (u' : (𝔸f K)ˣ) u,
        map_mul]
      ac_rfl
    rw [← ha, h_split, inv_mul_cancel_left]
    exact mul_mem h_x h_u
  have : Finite ((𝔸f K)ˣ ⧸ H) := Finite.of_surjective g hg
  exact finiteIndex_of_finite_quotient

/-- The finite ideles are nonarchimedean: the ideles `≡ 1 (mod N)` are open subgroups forming a
basis of neighbourhoods of `1`. -/
instance : NonarchimedeanGroup (𝔸f K)ˣ where
  is_nonarchimedean U hU := by
    obtain ⟨O, hOU, hO, h1⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨N, hN, hsub⟩ := exists_congruence_subset hO h1
    let V : Subgroup (𝔸f K)ˣ :=
      { carrier := {a | a ∈ idelesUnitOff (K := K) ∅ ∧ ∃ y ∈ Ô K, a.val = 1 + (N : 𝔸f K) * y}
        one_mem' := ⟨one_mem _, 0, zero_mem _, by rw [mul_zero, add_zero, Units.val_one]⟩
        mul_mem' := by
          rintro a b ⟨ha, y, hy, h_a⟩ ⟨hb, z, hz, h_b⟩
          refine ⟨mul_mem ha hb, y + z + (N : 𝔸f K) * (y * z),
            add_mem (add_mem hy hz) (mul_mem (natCast_mem _ N) (mul_mem hy hz)), ?_⟩
          rw [Units.val_mul, h_a, h_b]
          ring
        inv_mem' := by
          rintro a ⟨ha, y, hy, h_a⟩
          exact ⟨inv_mem ha, -((a⁻¹).val * y),
            neg_mem (mul_mem (val_mem_Ô_of_unit (inv_mem ha)) hy), inv_val_of_congr h_a⟩ }
    have hV_open : IsOpen (V : Set (𝔸f K)ˣ) := by
      obtain ⟨u, hu⟩ := isUnit_natCast_finAdele (E := K) hN
      have h_set : (V : Set (𝔸f K)ˣ) = (idelesUnitOff (K := K) ∅ : Set (𝔸f K)ˣ) ∩
          (fun a : (𝔸f K)ˣ ↦ (u⁻¹).val * (a.val - 1)) ⁻¹' (Ô K : Set (𝔸f K)) := by
        ext a
        refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨_, h, ?_⟩⟩
        · rintro ⟨y, hy, h_a⟩
          change (u⁻¹).val * (a.val - 1) ∈ Ô K
          rwa [h_a, add_sub_cancel_left, ← hu, Units.inv_mul_cancel_left]
        · rw [← hu, Units.mul_inv_cancel_left, add_sub_cancel]
      rw [h_set]
      exact (isOpen_idelesUnitOff ∅).inter
        (isOpen_Ô.preimage (continuous_const.mul (Units.continuous_val.sub continuous_const)))
    exact ⟨⟨V, hV_open⟩, fun a ⟨ha, y, hy, h_a⟩ ↦ hOU (hsub a ha y hy h_a)⟩

end New

end IdeleClasses

end
