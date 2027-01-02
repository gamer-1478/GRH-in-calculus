import Lib.Base

/-!
# Finite adeles of number fields

Model: a finite adele is a family of coordinates, one in each completion, integral at all but
finitely many places. The topology is given by congruences: the sets `N · Ô E`, `N ≠ 0`, are a basis
of neighbourhoods of `0`. Density of `𝓞 E` is the Chinese remainder theorem plus approximation at
each place; idempotents are coordinate projections; base change along `L / K` is a change of
coordinates whose inverse has bounded denominators (read off with the trace dual basis); Galois
descent is averaging over the Galois group.
-/

noncomputable section

section AdeleDefs

open NumberField Ideal IsDedekindDomain Filter Valued IsCMField RestrictedProduct Set
  IsLocalRing HeightOneSpectrum WithZeroTopology WithZero adicCompletion UniformSpace.Completion
open scoped Classical Topology

namespace New

variable (E : Type*) [Field E]

/-- A choice, for each infinite place w of E, of a complex embedding Φ w of E that induces w. -/
class PlaceEmbedding where
  /-- For each infinite place w, a complex embedding of E. -/
  Φ : InfinitePlace E → E →+* ℂ
  /-- The embedding Φ w induces the place w. -/
  mk_Φ (w : InfinitePlace E) : InfinitePlace.mk (Φ w) = w

export PlaceEmbedding (Φ mk_Φ)

attribute [simp] mk_Φ

instance (priority := low) : PlaceEmbedding E where
  Φ := InfinitePlace.embedding
  mk_Φ := InfinitePlace.mk_embedding

/-- A CM number field E together with a choice, for each infinite place w of E, of a complex
embedding of E that induces w. -/
class CMType extends NumberField E, IsCMField E, PlaceEmbedding E

variable [NumberField E]

/-- A number field is integral over `ℚ`. The instance `Star E` on a CM field needs this fact. -/
instance isIntegral_rat : Algebra.IsIntegral ℚ E := .of_finite ℚ E

/-- The set of finite places of E, that is, nonzero prime ideals of its ring of integers. -/
abbrev FinPlace : Type _ := HeightOneSpectrum (𝓞 E)

/-- The ring of finite adeles of the number field E. -/
abbrev 𝔸f : Type _ := FiniteAdeleRing (𝓞 E) E

instance : DecidableEq (InfinitePlace E) := Classical.decEq _

/-- The product of one copy of ℂ for each infinite place of E with the finite adeles of E. It is the
adele ring of E when E is totally complex. -/
abbrev 𝔸 : Type _ := (InfinitePlace E → ℂ) × 𝔸f E

variable {E} (w : FinPlace E)

/-- The diagonal embedding of E in its adeles. -/
@[simps! apply_fst apply_snd]
def toAdele [PlaceEmbedding E] : E →+* 𝔸 E := RingHom.prod (RingHom.pi Φ) (algebraMap E (𝔸f E))

instance [PlaceEmbedding E] : Coe E (𝔸 E) := ⟨toAdele⟩

instance : Coe E (𝔸f E) := ⟨algebraMap E (𝔸f E)⟩

/-- The completion E_w of E at the finite place w. -/
abbrev LocField : Type _ := w.adicCompletion E

/-- The ring of integers of the completion E_w of E at the finite place w. -/
abbrev LocInt : ValuationSubring (adicCompletion E w) := w.adicCompletionIntegers E

instance : CommSemiring (LocInt w) := CommRing.toCommSemiring

instance : @IsLocalRing (LocInt w) CommRing.toCommSemiring.toSemiring := inferInstance

/-- The residue field of the completion E_w of E at the finite place w. -/
@[instance_reducible]
def ResField : Type _ := IsLocalRing.ResidueField (LocInt w)
  deriving Field, Algebra (𝓞 E)

/-- The absolute norm of the prime ideal w, that is, the order of its residue field. -/
abbrev FinPlace.q : ℕ := w.asIdeal.absNorm

@[simp] lemma FinPlace.one_lt_q : 1 < w.q := one_lt_absNorm w

lemma FinPlace.q_sub_one_pos : 0 < w.q - 1 := Nat.sub_pos_of_lt w.one_lt_q

lemma FinPlace.one_le_q : 1 ≤ w.q := w.one_lt_q.le

lemma FinPlace.q_pos : 0 < w.q := zero_lt_one.trans w.one_lt_q

lemma FinPlace.q_ne_zero : w.q ≠ 0 := w.q_pos.ne'

/-- The four consequences of `1 < w.q`, collected for `simp`. -/
@[simp] lemma FinPlace.q_bounds : 0 < w.q - 1 ∧ w.q ≠ 0 ∧ 1 ≤ w.q ∧ 0 < w.q :=
  ⟨w.q_sub_one_pos, w.q_ne_zero, w.one_le_q, w.q_pos⟩

/-- A chosen uniformiser of the completion of E at the finite place w. -/
def uniformizer : (adicCompletion E w)ˣ :=
  Units.mk0 (w.valuedAdicCompletion_surjective E (exp (-1))).choose (by grind [exp_pos])

/-- The chosen uniformiser at w has valuation exp (-1), the largest value less than 1. -/
@[simp] lemma v_uniformizer : v (uniformizer w).val = exp (-1) := by
  simpa [uniformizer] using (w.valuedAdicCompletion_surjective E (exp (-1))).choose_spec

/-- The ring homomorphism sending a finite adele to its component in E_w. -/
def evalAt : 𝔸f E →+* LocField w := evalRingHom (fun v ↦ LocField v) w

@[simp] lemma evalAt_apply (x : 𝔸f E) : evalAt w x = x w := rfl

set_option synthInstance.maxHeartbeats 200000 in
/-- The map sending a in E_w to the finite adele with component a at w and 0 elsewhere, a ring
homomorphism that does not preserve 1. -/
def singleAdele : LocField w →ₙ+* 𝔸f E where
  toFun := RestrictedProduct.single LocInt w
  map_mul' x y := Subtype.ext (Pi.single_mul w x y)
  map_zero' := single_zero LocInt w
  map_add' := single_add LocInt w

@[simp] lemma singleAdele_same (x : LocField w) : singleAdele w x w = x := dite_eq_left rfl

@[simp]
lemma singleAdele_of_ne {v w : FinPlace E} (hv : v ≠ w) (x : LocField w) : singleAdele w x v = 0 :=
  dite_eq_right hv

variable (E) in
/-- The subring Ô of finite adeles of E that are integral at every finite place. -/
def Ô : Subring (𝔸f E) := ⨅ w : FinPlace E, (LocInt w).toSubring.comap (evalAt w)

/-- A finite adele x is integral if and only if each of its components has valuation at most 1. -/
lemma mem_Ô {x : 𝔸f E} : x ∈ Ô E ↔ ∀ w : HeightOneSpectrum (𝓞 E), v (x w) ≤ 1 := Subring.mem_iInf

/-- Reduction modulo w: the ring homomorphism from the integral finite adeles to the residue
field at w. -/
def reduceAt : Ô E →+* ResField w :=
  (residue (LocInt w)).comp
    (((evalAt w).domRestrict (Ô E)).codRestrict (LocInt w) fun x ↦ mem_Ô.1 x.2 w)

instance : MeasurableSpace (LocField w) := borel _

instance : BorelSpace (LocField w) := ⟨rfl⟩

instance : MeasurableSpace (𝔸f E) := borel _

instance : BorelSpace (𝔸f E) := ⟨rfl⟩

/-- The structure of ring with involution on a commutative ring R given by a ring endomorphism
whose square is the identity. -/
abbrev starRingOfInvolution {R : Type*} [CommRing R] (star : R →+* R)
    (star_involutive : Function.Involutive star) : StarRing R where
  star := star
  star_involutive := star_involutive
  star_mul a b := (map_mul star a b).trans (mul_comm _ _)
  star_add := map_add star

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L)
  {w : FinPlace K} (x : 𝓞 K)

/-! ### Valuations on the completions -/

/-- The valuation v of the completion at w extends the w-adic valuation of K. -/
@[local simp]
lemma v_algebraMap_eq_valuation {w : FinPlace K} (x : K) :
    v (algebraMap K (LocField w) x) = w.valuation K x :=
  valued_coe ..

lemma mem_LocInt {w : FinPlace K} {x : adicCompletion K w} : x ∈ LocInt w ↔ v x ≤ 1 := .rfl

/-- On the ring of integers of K, the valuation of the completion at w is the w-adic valuation. -/
lemma v_algebraMap_eq_intValuation : v (algebraMap K (LocField w) x) = w.intValuation x := by
  simp [valuation_of_algebraMap]

lemma v_algebraMap_eq_one {w : FinPlace K} {x : 𝓞 K} (hx : x ∉ w.asIdeal) :
    v (algebraMap K (LocField w) x) = 1 :=
  (v_algebraMap_eq_intValuation x).trans (intValuation_eq_one_iff.2 hx)

@[local fun_prop] lemma continuous_v {w : FinPlace K} : Continuous (v : LocField w → ℤᵐ⁰) :=
  continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective K)

/-- Only finitely many finite places of K divide a given nonzero natural number n. -/
lemma finite_natCast_mem (n : ℕ) [NeZero n] : {v : FinPlace K | (n : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h_ne : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using NeZero.ne n
  exact (Ideal.finite_factors h_ne).subset fun v hv ↦ Ideal.dvd_span_singleton.2 hv

/-! ### Approximation at one place -/

/-- Natural numbers are integral at every place. -/
lemma v_natCast_le_one (w : FinPlace K) (n : ℕ) : v (n : LocField w) ≤ 1 :=
  mem_LocInt.1 (natCast_mem (LocInt w) n)

/-- The norm of `w` lies in `w`, so it is divisible by a uniformiser. -/
lemma v_q_le (w : FinPlace K) : v (w.q : LocField w) ≤ exp (-1) := by
  have h := v_algebraMap_eq_intValuation (w := w) (w.q : 𝓞 K)
  have h_cast : ((w.q : 𝓞 K) : K) = (w.q : K) := map_natCast (algebraMap (𝓞 K) K) w.q
  rw [h_cast, map_natCast] at h
  have h_mem : (w.q : 𝓞 K) ∈ w.asIdeal ^ 1 := by
    rw [pow_one]
    exact Ideal.absNorm_mem _
  rw [h]
  exact (w.intValuation_le_pow_iff_mem _ 1).2 h_mem

/-- The balls `v y ≤ exp (-n)` are a basis of neighbourhoods of `0` in the completion. -/
lemma exists_exp_neg_subset (w : FinPlace K) {U : Set (LocField w)} (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, ∀ y : LocField w, v y ≤ exp (-(n : ℤ)) → y ∈ U := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hU
  have h_lt : v (uniformizer w).val < 1 := by
    rw [v_uniformizer, ← exp_zero, exp_lt_exp]
    norm_num
  have h_ball : {y : LocField w | Valued.v.restrict y < γ.1} ∈ 𝓝 (0 : LocField w) :=
    Valued.mem_nhds_zero.2 ⟨γ, subset_rfl⟩
  obtain ⟨n, hn⟩ := ((Valued.tendsto_zero_pow_of_v_lt_one h_lt).eventually_mem h_ball).exists
  have h_pow : v ((uniformizer w).val ^ n) = exp (-(n : ℤ)) := by
    rw [map_pow, v_uniformizer, ← exp_nsmul]
    simp
  refine ⟨n, fun y hy ↦ hγ ?_⟩
  exact lt_of_le_of_lt (Valued.v.restrict_le_iff.2 (hy.trans_eq h_pow.symm)) hn

lemma isOpen_v_lt (w : FinPlace K) (γ : WithZero (Multiplicative ℤ)) :
    IsOpen {x : LocField w | v x < γ} :=
  isOpen_lt continuous_v (by fun_prop)

/-- Every local integer is approximated by algebraic integers to any order. -/
lemma exists_int_approx (w : FinPlace K) (x : LocInt w) (n : ℤ) :
    ∃ a : 𝓞 K, v (algebraMap K (adicCompletion K w) a - x.val) < exp n := by
  -- first an element `y` of `K` in a ball of radius at most `1`; it is then integral at `w`
  have h_open : IsOpen {z : LocField w | v (z - x.val) < exp (min n 0)} :=
    (isOpen_v_lt w (exp (min n 0))).preimage (continuous_sub_right x.val)
  obtain ⟨y, hy⟩ : ∃ y : K, v (algebraMap K (LocField w) y - x.val) < exp (min n 0) :=
    (w.denseRange_algebraMap K).exists_mem_open h_open ⟨x.val, by simp [exp_pos]⟩
  have h_one : exp (min n 0) ≤ (1 : ℤᵐ⁰) := by
    rw [← exp_zero, exp_le_exp]
    exact min_le_right _ _
  have h_int : w.valuation K y ≤ 1 := by
    rw [← v_algebraMap_eq_valuation]
    have h_sum := v.map_add_le (hy.le.trans h_one) (mem_LocInt.1 x.2)
    rwa [sub_add_cancel] at h_sum
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 K, w.valuation K (a - y) < exp (min n 0) :=
    w.exists_valuation_sub_lt_of_integer h_int (expEquiv (min n 0))
  rw [← v_algebraMap_eq_valuation, map_sub] at ha
  have h_sum := v.map_add_lt ha hy
  rw [sub_add_sub_cancel] at h_sum
  exact ⟨a, h_sum.trans_le (exp_le_exp.2 (min_le_left _ _))⟩

/-! ### Functoriality in the number field -/

/-- For f: K → L and a finite place w of L, the finite place of K below w. -/
def FinPlace.comap (w : FinPlace L) : FinPlace K :=
  let := f.toAlgebra
  w.under (𝓞 K)

/-- For an extension L/K, the finite place of K below the finite place w of L. -/
abbrev FinPlace.below (K : Type*) [Field K] [Algebra K L] (w : FinPlace L) : FinPlace K :=
  comap (algebraMap K L) w

/-- Two continuous maps to a Hausdorff space that agree on a dense family agree everywhere. -/
lemma _root_.DenseRange.eq {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {e : ι → X} (he : DenseRange e) {f g : X → Y} (h_agree : ∀ i : ι, f (e i) = g (e i))
    (hf_cont : Continuous f := by fun_prop) (hg_cont : Continuous g := by fun_prop) (x : X) :
    f x = g x :=
  congrFun (he.equalizer hf_cont hg_cont (funext h_agree)) x

variable {u : FinPlace K} {w : FinPlace L}

/-- For a finite place w of L above the finite place u of K, the continuous extension of
`f : K → L` to a homomorphism of the completions at u and at w. -/
def locMap (h : w.comap f = u) : adicCompletion K u →+* adicCompletion L w :=
  let := f.toAlgebra
  have : w.1.LiesOver u.1 := .mk (congrArg HeightOneSpectrum.asIdeal h).symm
  (equiv L w).symm.toRingHom.comp
    ((mapRingHom _ (uniformContinuous_algebraMap_liesOver K L u w).continuous).comp
      (equiv K u).toRingHom)

@[fun_prop] lemma continuous_locMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    Continuous (locMap f hw) :=
  continuous_induced_rng.mpr (continuous_map.comp (by fun_prop))

/-- The map of completions `locMap f hw` extends the field homomorphism `f : K →+* L`. -/
@[simp] lemma locMap_algebraMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) (x : K) :
    locMap f hw (algebraMap K (adicCompletion K u) x) =
      algebraMap L (adicCompletion L w) (f x) := by
  let : Algebra K L := f.toAlgebra
  have : w.asIdeal.LiesOver u.asIdeal := .mk (congrArg HeightOneSpectrum.asIdeal hw).symm
  let φ : WithVal (u.valuation K) →+* WithVal (w.valuation L) := algebraMap _ _
  have hφ : Continuous φ := (uniformContinuous_algebraMap_liesOver K L u w).continuous
  let x' : WithVal (u.valuation K) := algebraMap K _ x
  change (equiv L w).symm (mapRingHom φ hφ x') = (equiv L w).symm (φ x')
  rw [mapRingHom_coe]

attribute [irreducible] locMap

/-- Along the map of completions `locMap f hw` the valuation `v` is raised to some nonzero power
`e`, the order to which a uniformiser at `u` vanishes at `w`. -/
lemma exists_v_locMap_eq_pow {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ x : adicCompletion K u, v (locMap f hw x) = v x ^ e := by
  have h_int (a : 𝓞 K) : locMap f hw (algebraMap K (LocField u) a) =
      algebraMap L (LocField w) (RingOfIntegers.mapRingHom f a : 𝓞 L) :=
    locMap_algebraMap f hw a
  -- integers go to integers, by approximating with global integers
  have h_le (x : LocField u) (hx : v x ≤ 1) : v (locMap f hw x) ≤ 1 := by
    by_contra h_not
    have h_open : IsOpen {z : LocField w | 1 < v z} := isOpen_lt continuous_const continuous_v
    have h_near : (fun y ↦ locMap f hw (x + y)) ⁻¹' {z | 1 < v z} ∈ 𝓝 (0 : LocField u) :=
      (h_open.preimage ((continuous_locMap f hw).comp (continuous_const_add x))).mem_nhds
        (by simpa using h_not)
    obtain ⟨n, hn⟩ := exists_exp_neg_subset u h_near
    obtain ⟨a, ha⟩ := exists_int_approx u ⟨x, hx⟩ (-(n : ℤ))
    have h_big : 1 < v (locMap f hw (x + (algebraMap K (LocField u) a - x))) := hn _ ha.le
    rw [add_sub_cancel, h_int, v_algebraMap_eq_intValuation] at h_big
    exact absurd h_big (not_lt.2 (w.intValuation_le_one _))
  have h_unit (x : LocField u) (hx : v x = 1) : v (locMap f hw x) = 1 := by
    have h0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have h_pos : 0 < v (locMap f hw x) :=
      zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h0))
    have h_inv := h_le x⁻¹ (by rw [map_inv₀, hx, inv_one])
    rw [map_inv₀, map_inv₀] at h_inv
    exact le_antisymm (h_le x hx.le) ((inv_le_one₀ h_pos).1 h_inv)
  -- compare with a uniformiser of `u`
  obtain ⟨a, ha⟩ := u.intValuation_exists_uniformizer
  obtain ⟨p, hp⟩ : ∃ p : LocField u, algebraMap K (LocField u) a = p := ⟨_, rfl⟩
  have h_p : v p = exp (-1 : ℤ) := by rw [← hp, v_algebraMap_eq_intValuation, ha]
  have h_p0 : p ≠ 0 := by
    rintro rfl
    rw [map_zero] at h_p
    exact exp_ne_zero h_p.symm
  have h_Pne : v (locMap f hw p) ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 h_p0)
  have h_Plt : v (locMap f hw p) < 1 := by
    have h_mem : a ∈ (FinPlace.comap f w).asIdeal := by
      rw [hw, ← u.intValuation_lt_one_iff_mem, ha, ← exp_zero, exp_lt_exp]
      norm_num
    rw [← hp, h_int, v_algebraMap_eq_intValuation, w.intValuation_lt_one_iff_mem]
    exact h_mem
  have h_log : log (v (locMap f hw p)) < 0 := by
    rwa [log_lt_iff_lt_exp h_Pne, exp_zero]
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = -log (v (locMap f hw p)) :=
    ⟨_, Int.toNat_of_nonneg (by omega)⟩
  have h_P : v (locMap f hw p) = exp (-(e : ℤ)) := by rw [he, neg_neg, exp_log h_Pne]
  have he0 : e ≠ 0 := by omega
  refine ⟨e, he0, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [he0]
  have h_vx : v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v x = exp k := ⟨_, (exp_log h_vx).symm⟩
  have h_one : v (x * p ^ k) = 1 := by
    rw [map_mul, map_zpow₀, h_p, hk, ← exp_zsmul, ← exp_add, ← exp_zero]
    simp
  have h_image := h_unit _ h_one
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀, h_P, ← exp_zsmul] at h_image
  rw [eq_inv_of_mul_eq_one_left h_image, hk, ← exp_neg, ← exp_nsmul]
  congr 1
  simp [mul_comm]

/-- The map of completions induced by a field homomorphism preserves and reflects integrality. -/
@[simp] lemma v_locMap_le_one_iff {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    {x : adicCompletion K u} : v (locMap f hw x) ≤ 1 ↔ v x ≤ 1 := by
  obtain ⟨e, he, h_pow⟩ := exists_v_locMap_eq_pow f hw
  rw [h_pow x, pow_le_one_iff he]

/-- The pullback of the valuation at w along the map of completions is equivalent to the valuation
at the place u below w. -/
lemma isEquiv_comap_locMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    (v.comap (locMap f hw)).IsEquiv v :=
  Valuation.isEquiv_of_val_le_one (by simp)

/-- If some value `log v (locMap f hw z)` is `±1`, then the map of completions preserves the
valuation. -/
lemma v_locMap_eq_of_isUnit_log {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    (h_unit : ∃ z : adicCompletion K u, IsUnit (v (locMap f hw z)).log) (x : adicCompletion K u) :
    v (locMap f hw x) = v x := by
  obtain ⟨e, -, h_pow⟩ := exists_v_locMap_eq_pow f hw
  obtain ⟨z, hz⟩ := h_unit
  rw [h_pow, log_pow, nsmul_eq_mul] at hz
  have h_e : e = 1 := Int.ofNat_isUnit.1 (isUnit_of_mul_isUnit_left hz) |> Nat.isUnit_iff.1
  rw [h_pow, h_e, pow_one]

/-- For a surjective field homomorphism f, the map of completions preserves the valuation. -/
lemma v_locMap_eq_of_surjective {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    (hf : Function.Surjective f) : ∀ x : adicCompletion K u, v (locMap f hw x) = v x := by
  obtain ⟨b, hb⟩ := w.valuation_surjective L (exp (1 : ℤ))
  obtain ⟨a, rfl⟩ := hf b
  refine v_locMap_eq_of_isUnit_log f hw ⟨algebraMap K (adicCompletion K u) a, ?_⟩
  rw [locMap_algebraMap, v_algebraMap_eq_valuation, hb, log_exp]
  exact isUnit_one

omit [NumberField K] in
/-- The map taking a place of L to the place of K below it has finite fibres: the places above `u`
divide the image of a nonzero element of `u`. -/
lemma tendsto_place_comap_cofinite : Tendsto (FinPlace.comap f) cofinite cofinite := by
  let : Algebra K L := f.toAlgebra
  refine .cofinite_of_finite_preimage_singleton fun u ↦ ?_
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u.ne_bot
  have h_ne : Ideal.span {RingOfIntegers.mapRingHom f a} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    intro h0
    have h_coe : f a = 0 := congrArg (fun z : 𝓞 L ↦ (z : L)) h0
    exact ha0 (RingOfIntegers.ext ((map_eq_zero f).1 h_coe))
  refine (Ideal.finite_factors h_ne).subset fun w hw ↦ Ideal.dvd_span_singleton.2 ?_
  have h_below : a ∈ (FinPlace.comap f w).asIdeal := by
    rw [show FinPlace.comap f w = u from hw]
    exact ha
  exact h_below

/-- For an embedding f: K → L of number fields, the induced ring homomorphism from the finite
adeles of K to those of L. -/
def adeleMap : 𝔸f K →+* 𝔸f L :=
  mapAlongRingHom LocField LocField (FinPlace.comap f) (tendsto_place_comap_cofinite f)
    (fun _ ↦ locMap f rfl) (by simp [MapsTo, mem_LocInt])

variable (K L) in
/-- For an extension of number fields L over K, the inclusion of the finite adeles of K in those
of L. -/
abbrev finAdeleIncl [Algebra K L] : 𝔸f K →+* 𝔸f L := adeleMap (algebraMap K L)

/-- The component at w of the image of a finite adele x is the image of the component of x at the
place u below w. -/
lemma adeleMap_apply {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) (x : 𝔸f K) :
    adeleMap f x w = locMap f hw (x u) := by
  subst hw
  rfl

@[fun_prop] lemma continuous_adeleMap : Continuous (adeleMap f) :=
  mapAlong_continuous LocField LocField (FinPlace.comap f) (tendsto_place_comap_cofinite f) _
    (by simp [MapsTo, mem_LocInt]) fun _ ↦ continuous_locMap f rfl

/-- The homomorphism of finite adeles induced by f extends f. -/
@[simp] lemma adeleMap_algebraMap (x : K) : adeleMap f x = f x := by
  ext1 w
  exact (adeleMap_apply f rfl _).trans (locMap_algebraMap f rfl x)

/-! ### CM fields: complex conjugation and roots of unity -/

variable [IsCMField E]

instance : StarRing (𝓞 E) := starRingOfInvolution (ringOfIntegersComplexConj E) (by aesop_cat)

@[simp, norm_cast] lemma coe_star_ringOfIntegers (x : 𝓞 E) : star x = star x.val := rfl

/-- A complex embedding φ of a CM field E commutes with complex conjugation. -/
@[simp] lemma map_star_complex (φ : E →+* ℂ) (x : E) : φ (star x) = star (φ x) :=
  complexEmbedding_complexConj ..

/-- An embedding f : K → L of CM fields commutes with complex conjugation. -/
lemma map_star_CM [IsCMField K] [IsCMField L] (x : K) : f (star x) = star (f x) := by
  let φ : L →+* ℂ := Φ Classical.ofNonempty
  exact φ.injective ((map_star_complex (φ.comp f) x).trans (map_star_complex φ (f x)).symm)

instance : InvolutiveStar (FinPlace E) where
  star := comap (starRingEnd (𝓞 E)) star_involutive.surjective
  star_involutive w := by
    refine HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
    change star (star x) ∈ w.asIdeal ↔ x ∈ w.asIdeal
    rw [star_star]

/-- The finite place w of the CM field E is split over the maximal real subfield: it differs
from its complex conjugate. -/
abbrev FinPlace.IsSplit (w : FinPlace E) : Prop := star w ≠ w

@[simp]
lemma mem_star_place {w : FinPlace E} {x : 𝓞 E} : x ∈ (star w).asIdeal ↔ star x ∈ w.asIdeal := .rfl

variable {u w : FinPlace E} (h : star u = w)

variable (E) in
/-- The CM field `E` contains a primitive root of unity of order `7! = 5040`. Then the integers of
`E` contain `i` with `i² = -1`, `ī = -i`, and `ω` with `ω + ω̄ = 1`, `ω ω̄ = 2`; so `E` is unramified
at the finite places over its maximal real subfield. -/
class HasPrimitiveRoot5040 [IsCMField E] : Prop where
  /-- `E` contains a primitive root of unity of order `7! = 5040`. -/
  exists_primitive_root : ∃ ζ : E, IsPrimitiveRoot ζ 5040

/-- Complex conjugation inverts the roots of unity in `𝓞 E`: they lie on the unit circle in every
complex embedding. -/
lemma star_mul_self_of_isPrimitiveRoot {n : ℕ} {y : 𝓞 E} (hn : n ≠ 0)
    (hy : IsPrimitiveRoot y n) : star y * y = 1 := by
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have h_pow : (y : E) ^ n = 1 := by
    exact_mod_cast congrArg (fun z : 𝓞 E ↦ (z : E)) hy.pow_eq_one
  have h_norm : ‖φ (y : E)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h_pow, map_one]) hn
  have h_one : star (y : E) * (y : E) = 1 := by
    apply φ.injective
    rw [map_mul, map_star_complex, map_one, ← starRingEnd_apply, Complex.conj_mul', h_norm]
    norm_num
  exact RingOfIntegers.ext h_one

/-- If `E` has a primitive 5040-th root of unity, then `𝓞 E` has a primitive `n`-th root of unity
for each divisor `n` of `5040`. -/
lemma HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd [HasPrimitiveRoot5040 E] {n : ℕ}
    (hn : n ∣ 5040) : ∃ y : 𝓞 E, IsPrimitiveRoot y n := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : E, IsPrimitiveRoot ζ 5040 := exists_primitive_root
  obtain ⟨d, hd⟩ := hn
  exact ⟨hζ.toInteger ^ d,
    hζ.toInteger_isPrimitiveRoot.pow (by norm_num) (hd.trans (mul_comm n d))⟩

/-- The integers of `E` contain a square root of `-1`, and conjugation negates it. -/
lemma HasPrimitiveRoot5040.exists_mul_self_eq_neg_one [HasPrimitiveRoot5040 E] :
    ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i := by
  obtain ⟨i, hi⟩ : ∃ i : 𝓞 E, IsPrimitiveRoot i 4 := exists_isPrimitiveRoot_of_dvd (by norm_num)
  have h_sq : i * i = -1 := by
    have h4 : i * i * (i * i) = 1 := by
      have h := hi.pow_eq_one
      linear_combination h
    refine (mul_self_eq_one_iff.1 h4).resolve_left fun h2 ↦ ?_
    exact hi.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num) ((sq i).trans h2)
  have h_inv : star i * i = 1 := star_mul_self_of_isPrimitiveRoot (by norm_num) hi
  exact ⟨i, h_sq, by linear_combination (-i) * h_inv + star i * h_sq⟩

/-- The integers of `E` contain an element of trace `1` and norm `2` over the maximal real
subfield, minus the quadratic Gauss period `η + η² + η⁴` of a primitive 7th root of unity. -/
lemma HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two [HasPrimitiveRoot5040 E] :
    ∃ ω : 𝓞 E, ω + star ω = 1 ∧ ω * star ω = 2 := by
  obtain ⟨η, hη⟩ : ∃ η : 𝓞 E, IsPrimitiveRoot η 7 := exists_isPrimitiveRoot_of_dvd (by norm_num)
  have h_pow : η ^ 7 = 1 := hη.pow_eq_one
  have h_sum : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 + η ^ 5 + η ^ 6 = 0 := by
    simpa [Finset.sum_range_succ] using hη.geom_sum_eq_zero (by norm_num)
  have h_inv : star η * η = 1 := star_mul_self_of_isPrimitiveRoot (by norm_num) hη
  have h_star : star η = η ^ 6 := by linear_combination η ^ 6 * h_inv - star η * h_pow
  obtain ⟨s, hs⟩ : ∃ s : 𝓞 E, η + η ^ 2 + η ^ 4 = s := ⟨_, rfl⟩
  -- the period is a root of `s² + s + 2` and its conjugate is the other root
  have h_quad : s * s = -s - 2 := by
    rw [← hs]
    linear_combination 2 * h_sum + η * h_pow
  have h_conj : star s = -1 - s := by
    rw [← hs]
    simp only [star_add, star_pow, h_star]
    linear_combination h_sum + (η ^ 5 + η ^ 3 * (η ^ 14 + η ^ 7 + 1)) * h_pow
  refine ⟨-s, ?_, ?_⟩
  · rw [star_neg, h_conj]
    ring
  · rw [star_neg, h_conj]
    linear_combination (-1 : 𝓞 E) * h_quad

/-- Both elements at once. -/
lemma HasPrimitiveRoot5040.exists_mul_self_eq_neg_one_and_mul_star_eq_two [HasPrimitiveRoot5040 E] :
    ∃ i ω : 𝓞 E, i * i = -1 ∧ star i = -i ∧ ω + star ω = 1 ∧ ω * star ω = 2 := by
  obtain ⟨i, hi_sq, hi_star⟩ := exists_mul_self_eq_neg_one (E := E)
  obtain ⟨ω, hω_trace, hω_norm⟩ := exists_add_star_eq_one_mul_star_eq_two (E := E)
  exact ⟨i, ω, hi_sq, hi_star, hω_trace, hω_norm⟩

/-- Some algebraic integer `y` of `E` differs from its complex conjugate by a unit. -/
lemma HasPrimitiveRoot5040.exists_isUnit_sub_star [HasPrimitiveRoot5040 E] :
    ∃ y : 𝓞 E, IsUnit (y - star y) := by
  obtain ⟨i, ω, hi_sq, hi_star, h_trace, -⟩ :=
    exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  have h_sub : i * ω - star (i * ω) = i := by
    rw [star_mul', hi_star]
    linear_combination i * h_trace
  refine ⟨i * ω, IsUnit.of_mul_eq_one (-i) ?_⟩
  rw [h_sub]
  linear_combination (-1 : 𝓞 E) * hi_sq

/-- For finite places u, w with ū = w, the homomorphism E_u → E_w of completions induced by
complex conjugation. -/
def conjLoc : adicCompletion E u →+* adicCompletion E w :=
  locMap (starRingEnd E) (star_eq_iff_star_eq.mp h)

@[simp] lemma v_conjLoc {u w : FinPlace E} (h : star u = w) (x : adicCompletion E u) :
    v (conjLoc h x) = v x :=
  v_locMap_eq_of_surjective _ _ starRingAut.surjective x

/-- The valuation of x̄ at the conjugate place w̄ equals the valuation of x at w. -/
@[simp] lemma valuation_star (w : FinPlace E) (x : E) :
    (star w).valuation E (star x) = w.valuation E x := by
  have h_map : conjLoc (rfl : star w = star w) (algebraMap E (LocField w) x) =
      algebraMap E (LocField (star w)) (star x) := locMap_algebraMap (starRingEnd E) _ x
  rw [← v_algebraMap_eq_valuation (star x), ← h_map, v_conjLoc, v_algebraMap_eq_valuation]

end New

end AdeleDefs

/-!
## Topology of local fields and finite adeles

The sets `N · Ô E`, for `N ≠ 0` natural, are a basis of neighbourhoods of `0`.
-/

namespace New

open NumberField IsDedekindDomain HeightOneSpectrum WithZero WithZeroTopology IsTopologicalAddGroup
  Valued integer RestrictedProduct Nat Set Fact IsRightUniformAddGroup IsIntegralClosure IsLocalRing
open scoped Topology

variable {E : Type*} [Field E] [NumberField E] (w : FinPlace E)

/-- Two elements of the valuation ring of v have the same residue exactly when the valuation of
their difference is less than 1. -/
lemma residue_eq_iff_valuation_sub_lt_one {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation F Γ} {a b : v.valuationSubring} :
    residue v.valuationSubring a = residue v.valuationSubring b ↔ v (a - b) < 1 :=
  Ideal.Quotient.eq.trans v.mem_maximalIdeal_iff

/-! ### The completions at finite places -/

/-- An algebraic integer x maps to 0 in the residue field at w exactly when x lies in w. -/
@[simp] lemma algebraMap_ResField_eq_zero {w : FinPlace E} {x : 𝓞 E} :
    algebraMap (𝓞 E) (ResField w) x = 0 ↔ x ∈ w.asIdeal :=
  residue_eq_iff_valuation_sub_lt_one.trans (by simp [valuation_lt_one_iff_mem])

/-- Every element of the residue field at w is the residue of an algebraic integer of E. -/
lemma algebraMap_ResField_surjective : Function.Surjective (algebraMap (𝓞 E) (ResField w)) := by
  rintro ⟨x⟩
  exact (exists_int_approx w x 0).imp fun a ha ↦ residue_eq_iff_valuation_sub_lt_one.2 ha

/-- The residue field at w has `w.q` elements, the absolute norm of w. -/
lemma card_ResField : Nat.card (ResField w) = w.q := by
  have h_ker : RingHom.ker (algebraMap (𝓞 E) (ResField w)) = w.asIdeal :=
    Ideal.ext fun x ↦ algebraMap_ResField_eq_zero
  have h_iso := Nat.card_congr
    (RingHom.quotientKerEquivOfSurjective (algebraMap_ResField_surjective w)).toEquiv
  rw [h_ker] at h_iso
  exact h_iso.symm

/-- The residue field at a finite place is finite. -/
instance instFiniteResField : Finite (ResField w) :=
  finite_of_card_ne_zero (by rw [card_ResField]; exact w.q_ne_zero)

instance : ProperSpace (LocField w) :=
  properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
    ⟨inferInstance, v.valuationSubring_isDiscreteValuationRing, instFiniteResField w⟩

/-- The ring of integers of the completion at a finite place is compact. -/
instance compactSpace_LocInt : CompactSpace (LocInt w) :=
  properSpace_iff_compactSpace_integer.mp inferInstance

lemma isCompact_LocInt : IsCompact (LocInt w : Set (LocField w)) :=
  isCompact_iff_compactSpace.mpr (compactSpace_LocInt w)

instance : CharZero (LocField w) := algebraRat.charZero _

deriving instance PolishSpace for LocField

instance (priority := low) : Countable E := (integralBasis E).repr.injective.countable

instance : Countable (FinPlace E) :=
  .of_preimage_singleton fun n ↦
    (Ideal.finite_setOfPred_absNorm_eq n).countable.preimage asIdeal_injective

/-! ### The topology of the finite adeles -/

instance : Fact (∀ w : FinPlace E, IsOpen (LocInt w).carrier) :=
  ⟨fun w ↦ isOpen_integer (LocField w)⟩

deriving instance T0Space, LocallyCompactSpace for 𝔸f E

lemma isCompact_Ô : IsCompact (Ô E : Set (𝔸f E)) := by
  have h_range : SetLike.coe (Ô E) = range (structureMap LocField (fun w ↦ LocInt w) .cofinite) :=
    (ext fun _ ↦ mem_Ô).trans (range_structureMap ..).symm
  rw [h_range]
  exact isCompact_range (X := ∀ w : FinPlace E, LocInt w) isEmbedding_structureMap.continuous

lemma isOpen_Ô : IsOpen (Ô E : Set (𝔸f E)) := by
  have h_set : ↑(Ô E) = {x : 𝔸f E | ∀ w : FinPlace E, x w ∈ LocInt w} := ext fun _ ↦ mem_Ô
  rw [h_set]
  exact isOpen_forall_mem out

@[fun_prop]
lemma continuous_evalAt : Continuous (evalAt w) := continuous_eval w

/-- The map sending a in E_w to the finite adele with component a at w and 0 elsewhere is
continuous. -/
@[fun_prop]
lemma continuous_singleAdele : Continuous (singleAdele w) := by
  classical
  let single' (x : LocField w) : Πʳ u : FinPlace E, [LocField u, LocInt u]_[.principal {w}ᶜ] :=
    ⟨singleAdele w x, by aesop⟩
  have h_cont : Continuous single' := continuous_rng_of_principal.2 (_root_.continuous_single w)
  exact (continuous_inclusion (𝓕 := .cofinite) (by simp)).comp h_cont

/-- An element of `E` is an integral finite adele exactly when it is an algebraic integer. -/
@[simp]
lemma algebraMap_mem_Ô {x : E} : ↑x ∈ Ô E ↔ IsIntegral ℤ x := by
  have key : (∀ w : FinPlace E, w.valuation E x ≤ 1) ↔ IsIntegral ℤ x :=
    ⟨fun h ↦ isIntegral_iff.2 (mem_integers_of_valuation_le_one E x h),
      fun hx w ↦ w.valuation_le_one ⟨x, hx⟩⟩
  simpa [mem_Ô] using key

/-- The image of an algebraic integer in the finite adeles is integral at every finite place. -/
lemma coe_mem_Ô (a : 𝓞 E) : ↑a ∈ Ô E := algebraMap_mem_Ô.2 a.isIntegral_coe

lemma isUnit_natCast_finAdele {d : ℕ} (hd : d ≠ 0) : IsUnit (d : 𝔸f E) := by
  have h_E : IsUnit (d : E) := (Nat.cast_ne_zero.2 hd).isUnit
  simpa only [map_natCast] using h_E.map (algebraMap E (𝔸f E))

set_option synthInstance.maxHeartbeats 400000 in
/-- Every neighbourhood of `0` contains `N · Ô E` for some `N ≠ 0`: a congruence condition of high
enough order at finitely many places. -/
lemma exists_natCast_mul_mem_of_mem_nhds {U : Set (𝔸f E)} (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ Ô E, (N : 𝔸f E) * x ∈ U := by
  have h_zero : structureMap LocField (fun w : FinPlace E ↦ LocInt w) .cofinite 0 = (0 : 𝔸f E) :=
    RestrictedProduct.ext _ _ fun _ ↦ rfl
  have hV : structureMap LocField (fun w : FinPlace E ↦ LocInt w) .cofinite ⁻¹' U ∈
      𝓝 (0 : ∀ w : FinPlace E, LocInt w) :=
    (isEmbedding_structureMap.continuous.tendsto' _ _ h_zero) hU
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI, t, ht, h_sub⟩ := hV
  have h_local (w : FinPlace E) :
      ∃ n : ℕ, ∀ y : LocInt w, v (y : LocField w) ≤ exp (-(n : ℤ)) → y ∈ t w := by
    obtain ⟨u, hu, hut⟩ := (mem_nhds_induced Subtype.val _ _).1 (ht w)
    obtain ⟨n, hn⟩ := exists_exp_neg_subset w hu
    exact ⟨n, fun y hy ↦ hut (hn _ hy)⟩
  choose n hn using h_local
  refine ⟨∏ w ∈ hI.toFinset, w.q ^ n w,
    Finset.prod_ne_zero_iff.2 fun w _ ↦ pow_ne_zero _ w.q_ne_zero, fun x hx ↦ ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∏ w ∈ hI.toFinset, w.q ^ n w = N := ⟨_, rfl⟩
  rw [hN]
  have h_int (w : FinPlace E) : (N : LocField w) * x w ∈ LocInt w :=
    mul_mem (natCast_mem (LocInt w) N) (mem_Ô.1 hx w)
  let a (w : FinPlace E) : LocInt w := ⟨(N : LocField w) * x w, h_int w⟩
  have h_eq : (N : 𝔸f E) * x =
      structureMap LocField (fun w : FinPlace E ↦ LocInt w) .cofinite a :=
    RestrictedProduct.ext _ _ fun _ ↦ rfl
  rw [h_eq]
  refine h_sub fun w hw ↦ hn w (a w) ?_
  obtain ⟨m, hm⟩ : w.q ^ n w ∣ N :=
    hN ▸ Finset.dvd_prod_of_mem (fun w : FinPlace E ↦ w.q ^ n w) (hI.mem_toFinset.2 hw)
  have h_pow : (exp (-1 : ℤ)) ^ n w = exp (-(n w : ℤ)) := by
    rw [← exp_nsmul]
    simp
  have h_N : v (N : LocField w) ≤ exp (-(n w : ℤ)) := by
    rw [hm, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, ← h_pow]
    exact (mul_le_mul' (pow_le_pow_left' (v_q_le w) _) (v_natCast_le_one w m)).trans_eq (mul_one _)
  change v ((N : LocField w) * x w) ≤ _
  rw [map_mul]
  exact (mul_le_mul' h_N (mem_Ô.1 hx w)).trans_eq (mul_one _)

/-- A set `U` is a neighbourhood of `0` in the finite adeles exactly when it contains `N * Ô E` for
some nonzero natural number `N`. -/
lemma mem_nhds_zero_finAdele_iff {U : Set (𝔸f E)} :
    U ∈ nhds 0 ↔ ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ Ô E, (N : 𝔸f E) * x ∈ U := by
  refine ⟨exists_natCast_mul_mem_of_mem_nhds, fun ⟨N, hN, hU⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := isUnit_natCast_finAdele (E := E) hN
  have h_nhds : {x : 𝔸f E | ↑u⁻¹ * x ∈ Ô E} ∈ 𝓝 0 :=
    (isOpen_Ô.preimage (continuous_const_mul (↑u⁻¹ : 𝔸f E))).mem_nhds (by simp)
  filter_upwards [h_nhds] with x hx
  have h := hU _ hx
  rwa [← hu, Units.mul_inv_cancel_left] at h

variable (E) in
/-- Let M be a module over the finite adeles of E with continuous scalar multiplication. For K
compact and U a neighbourhood of 0 in M, some nonzero natural number N has Nx in U for all x in
K. -/
lemma exists_natCast_smul_mem_of_isCompact {M : Type*} [AddCommMonoid M] [Module (𝔸f E) M]
    [TopologicalSpace M] [ContinuousSMul (𝔸f E) M] {K U : Set M} (hK : IsCompact K)
    (hU : U ∈ nhds 0) : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ K, (N : 𝔸f E) • x ∈ U := by
  have h_cont : Continuous fun p : 𝔸f E × M ↦ p.1 • p.2 := continuous_smul
  have h_small : ∀ᶠ a : 𝔸f E in 𝓝 0, ∀ x ∈ K, a • x ∈ U :=
    hK.eventually_forall_of_forall_eventually fun x _ ↦
      h_cont.tendsto' (0, x) 0 (zero_smul _ _) hU
  obtain ⟨N, hN, h⟩ := exists_natCast_mul_mem_of_mem_nhds h_small
  exact ⟨N, hN, fun x hx ↦ by simpa using h 1 (one_mem _) x hx⟩

/-- Finitely many finite adeles are carried into Ô E by one nonzero natural number. -/
lemma exists_forall_mul_mem_Ô {ι : Sort*} [Finite ι] (x : ι → 𝔸f E) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ i : ι, (N : 𝔸f E) * x i ∈ Ô E := by
  have h_nhds : ∀ᶠ a : 𝔸f E in 𝓝 0, ∀ i, a * x i ∈ Ô E := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    have h0 : (0 : 𝔸f E) * x i ∈ Ô E := by rw [zero_mul]; exact zero_mem _
    exact (isOpen_Ô.preimage (continuous_mul_const (x i))).mem_nhds h0
  obtain ⟨N, hN, h⟩ := exists_natCast_mul_mem_of_mem_nhds h_nhds
  refine ⟨N, hN, fun i ↦ ?_⟩
  have h1 := h 1 (one_mem _) i
  rwa [mul_one] at h1

/-- Every finite adele `y₀` has a neighbourhood `U` such that `(x - x') / c` is integral for any two
elements `x`, `x'` of `E` whose images lie in `U`. -/
lemma exists_mem_nhds_isIntegral_sub_div {E : Type*} [Field E] [NumberField E] (y₀ : 𝔸f E) {c : ℕ}
    (hc : c ≠ 0) :
    ∃ U ∈ nhds y₀, ∀ x x' : E, algebraMap E (𝔸f E) x ∈ U → algebraMap E (𝔸f E) x' ∈ U →
      IsIntegral ℤ ((x - x') / c) := by
  obtain ⟨u, hu⟩ := isUnit_natCast_finAdele (E := E) hc
  have hcont : Continuous fun y : 𝔸f E ↦ (↑u⁻¹ : 𝔸f E) * (y - y₀) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hmem : y₀ ∈ (fun y : 𝔸f E ↦ (↑u⁻¹ : 𝔸f E) * (y - y₀)) ⁻¹' (Ô E : Set (𝔸f E)) := by
    simp only [Set.mem_preimage, sub_self, mul_zero]
    exact zero_mem _
  refine ⟨_, (isOpen_Ô.preimage hcont).mem_nhds hmem, fun x x' hx hx' ↦ ?_⟩
  refine algebraMap_mem_Ô.1 ?_
  have h_eq : algebraMap E (𝔸f E) ((x - x') / c) =
      ↑u⁻¹ * (algebraMap E (𝔸f E) x - y₀) - ↑u⁻¹ * (algebraMap E (𝔸f E) x' - y₀) := by
    rw [← mul_sub, sub_sub_sub_cancel_right, ← map_sub, Units.eq_inv_mul_iff_mul_eq, hu,
      ← map_natCast (algebraMap E (𝔸f E)), ← map_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hc)]
  rw [h_eq]
  exact sub_mem hx hx'

@[simp]
lemma finAdele_mul_apply (x y : 𝔸f E) (w : HeightOneSpectrum (𝓞 E)) : (x * y) w = x w * y w := rfl

/-- A finite adele x equals c y for some integral y if and only if v (x w) ≤ v (c w) at every
finite place w: take y w = x w / c w. -/
lemma exists_eq_mul_iff_v_le {x c : 𝔸f E} :
    (∃ y ∈ Ô E, x = c * y) ↔ ∀ w : HeightOneSpectrum (𝓞 E), v (x w) ≤ v (c w) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩ w
    rw [finAdele_mul_apply, map_mul]
    exact (mul_le_mul' le_rfl (mem_Ô.1 hy w)).trans_eq (mul_one _)
  have h_int (w : FinPlace E) : x w / c w ∈ LocInt w := by
    rw [mem_LocInt, map_div₀]
    exact div_le_one_of_le₀ (h w) (by simp)
  refine ⟨(structureMap LocField (fun w ↦ LocInt w) .cofinite fun w ↦ ⟨x w / c w, h_int w⟩ : 𝔸f E),
    mem_Ô.2 fun w ↦ h_int w, RestrictedProduct.ext _ _ fun w ↦ ?_⟩
  change x w = c w * (x w / c w)
  by_cases hc : c w = 0
  · have h0 := h w
    rw [hc, map_zero, le_zero_iff, map_eq_zero] at h0
    rw [h0, hc, zero_mul]
  · exact (mul_div_cancel₀ _ hc).symm

instance : Algebra (𝓞 E) (Ô E) := ((algebraMap ..).codRestrict _ coe_mem_Ô).toAlgebra

@[simp]
lemma coe_algebraMap_Ô (x : 𝓞 E) : (algebraMap (𝓞 E) (Ô E) x).val = ↑x := rfl

/-! ### Density of `𝓞 E` and `E`, and complex conjugation -/

/-- Chinese remainder theorem at the finite places: some algebraic integer `b` is congruent to
`c w` modulo `w ^ m w` at every place `w`. -/
lemma exists_forall_sub_mem_asIdeal_pow {m : FinPlace E → ℕ} (hm : m.HasFiniteSupport)
    (c : FinPlace E → 𝓞 E) : ∃ b : 𝓞 E, ∀ w : FinPlace E, b - c w ∈ w.asIdeal ^ m w := by
  obtain ⟨b, hb⟩ := exists_forall_sub_mem_ideal (s := hm.toFinset) asIdeal m
    (fun w _ ↦ w.prime) (fun _ _ _ _ h_ne ↦ asIdeal_injective.ne h_ne) fun w ↦ c w
  refine ⟨b, fun w ↦ ?_⟩
  by_cases hw : m w = 0
  · rw [hw, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  · exact hb w (hm.mem_toFinset.2 hw)

/-- For a nonzero algebraic integer a, every integral finite adele x is congruent modulo a to an
algebraic integer b. -/
lemma exists_dvd_algebraMap_sub {a : 𝓞 E} (ha : a ≠ 0) (x : Ô E) :
    ∃ b : 𝓞 E, algebraMap (𝓞 E) (Ô E) a ∣ algebraMap (𝓞 E) (Ô E) b - x := by
  -- the order of `a` at `w`, read off from its valuation
  have h_ex (w : FinPlace E) : ∃ m : ℕ, w.intValuation a = exp (-(m : ℤ)) := by
    have h0 : w.intValuation a ≠ 0 := w.intValuation_ne_zero a ha
    have h_log : log (w.intValuation a) ≤ 0 := by
      rw [log_le_iff_le_exp h0, exp_zero]
      exact w.intValuation_le_one a
    refine ⟨(-log (w.intValuation a)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), neg_neg, exp_log h0]
  choose m hm using h_ex
  have h_supp : m.HasFiniteSupport := by
    have h_ne : Ideal.span {a} ≠ 0 := by
      rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    refine (Ideal.finite_factors h_ne).subset fun w hw ↦ Ideal.dvd_span_singleton.2 ?_
    by_contra h_not
    have h1 : w.intValuation a = 1 := intValuation_eq_one_iff.2 h_not
    rw [hm w, ← exp_zero] at h1
    have h2 := exp_injective h1
    exact hw (by omega)
  have h_approx (w : FinPlace E) :
      ∃ c : 𝓞 E, v (algebraMap E (LocField w) c - x.val w) < exp (-(m w : ℤ)) :=
    exists_int_approx w ⟨x.val w, mem_Ô.1 x.property w⟩ (-(m w : ℤ))
  choose c hc using h_approx
  obtain ⟨b, hb⟩ := exists_forall_sub_mem_asIdeal_pow h_supp c
  have h_le (w : FinPlace E) :
      v (algebraMap E (LocField w) b - x.val w) ≤ v (algebraMap E (LocField w) a) := by
    have h_glue : v (algebraMap E (LocField w) ↑(b - c w)) ≤ exp (-(m w : ℤ)) := by
      rw [v_algebraMap_eq_intValuation]
      exact (w.intValuation_le_pow_iff_mem _ _).2 (hb w)
    have h_sum := v.map_add_le h_glue (hc w).le
    rw [v_algebraMap_eq_intValuation (x := a), hm w]
    simpa using h_sum
  obtain ⟨y, hy, hy_eq⟩ : ∃ y ∈ Ô E, (b : 𝔸f E) - x.val = (a : 𝔸f E) * y :=
    exists_eq_mul_iff_v_le.2 h_le
  exact ⟨b, ⟨y, hy⟩, Subtype.ext hy_eq⟩

/-- The algebraic integers of `E` are dense in `Ô E`. -/
lemma denseRange_algebraMap_Ô : DenseRange (algebraMap (𝓞 E) (Ô E)) := by
  intro x
  refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_induced Subtype.val _ _).1 hU
  have h_zero : (fun z ↦ (x : 𝔸f E) + z) ⁻¹' W ∈ 𝓝 0 :=
    (continuous_const_add (x : 𝔸f E)).tendsto' 0 _ (add_zero _) hW
  obtain ⟨N, hN, h_sub⟩ := mem_nhds_zero_finAdele_iff.1 h_zero
  obtain ⟨b, y, hy⟩ : ∃ (b : 𝓞 E) (y : Ô E),
      algebraMap (𝓞 E) (Ô E) b - x = algebraMap (𝓞 E) (Ô E) N * y :=
    exists_dvd_algebraMap_sub (Nat.cast_ne_zero.2 hN) x
  have h_val : (b : 𝔸f E) - x.val = (N : 𝔸f E) * y.val := by
    simpa using congrArg Subtype.val hy
  have h_mem : (x : 𝔸f E) + (N : 𝔸f E) * y.val ∈ W := h_sub y.val y.2
  rw [← h_val, add_sub_cancel] at h_mem
  exact ⟨algebraMap (𝓞 E) (Ô E) b, hWU h_mem, b, rfl⟩

/-- The number field `E` is dense in its ring `𝔸f E` of finite adeles (strong approximation). -/
lemma denseRange_algebraMap_finAdele : DenseRange ((↑) : E → 𝔸f E) := by
  intro x
  -- clear denominators, approximate by an integer, and divide again
  obtain ⟨N, hN, hx⟩ := exists_forall_mul_mem_Ô fun _ : Unit ↦ x
  obtain ⟨u, hu⟩ := isUnit_natCast_finAdele (E := E) hN
  have h_cont : Continuous fun t : Ô E ↦ ↑u⁻¹ * (t : 𝔸f E) :=
    continuous_const.mul continuous_subtype_val
  have h_maps : MapsTo (fun t : Ô E ↦ ↑u⁻¹ * (t : 𝔸f E)) (range (algebraMap (𝓞 E) (Ô E)))
      (range ((↑) : E → 𝔸f E)) := by
    rintro _ ⟨b, rfl⟩
    refine ⟨(b : E) / N, ?_⟩
    change algebraMap E (𝔸f E) ((b : E) / N) = ↑u⁻¹ * algebraMap E (𝔸f E) (b : E)
    rw [Units.eq_inv_mul_iff_mul_eq, hu, ← map_natCast (algebraMap E (𝔸f E)), ← map_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN)]
  have h := map_mem_closure h_cont (denseRange_algebraMap_Ô ⟨(N : 𝔸f E) * x, hx ()⟩) h_maps
  change ↑u⁻¹ * ((N : 𝔸f E) * x) ∈ closure (range ((↑) : E → 𝔸f E)) at h
  rwa [← hu, Units.inv_mul_cancel_left] at h

/-- Every finite adele is the sum of an element of `E` and an integral finite adele. -/
lemma exists_sub_mem_Ô (x : 𝔸f E) : ∃ a : E, x - a ∈ Ô E :=
  denseRange_algebraMap_finAdele.exists_mem_open
    (isOpen_Ô.preimage (continuous_const.sub continuous_id : Continuous fun z : 𝔸f E ↦ x - z))
    ⟨x, by simp⟩

/-- The congruence sets `N · Ô E` form a countable basis of neighbourhoods of `0`. -/
lemma hasBasis_nhds_zero_finAdele :
    (𝓝 (0 : 𝔸f E)).HasBasis (fun N : ℕ ↦ N ≠ 0) fun N ↦
      (fun x ↦ (N : 𝔸f E) * x) '' (Ô E : Set (𝔸f E)) :=
  ⟨fun _ ↦ mem_nhds_zero_finAdele_iff.trans
    (exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_mem_image.symm)⟩

attribute [local instance] rightUniformSpace isUniformAddGroup_of_addCommGroup
  completeSpace_of_weaklyLocallyCompactSpace in
instance : PolishSpace (𝔸f E) := by
  have : TopologicalSpace.SeparableSpace (𝔸f E) := denseRange_algebraMap_finAdele.separableSpace'
  have : (nhds (0 : 𝔸f E)).IsCountablyGenerated :=
    (Filter.HasCountableBasis.mk (hasBasis_nhds_zero_finAdele (E := E))
      (Set.to_countable _)).isCountablyGenerated
  have := IsUniformAddGroup.uniformity_countably_generated (α := 𝔸f E)
  constructor

end New

/-!
## Functoriality under embeddings of number fields

Identities between adelic maps are checked on the field, which is dense.
-/

section AdeleMap

open NumberField

namespace New

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [Field M]
  [NumberField M] (g : L →+* M) (f : K →+* L)

omit [NumberField K] in
/-- An integer of `K` lies in the place below `w` if and only if its image lies in `w`. -/
@[simp]
lemma FinPlace.mem_comap {w : FinPlace L} {x : 𝓞 K} :
    x ∈ (comap f w).asIdeal ↔ RingOfIntegers.mapRingHom f x ∈ w.asIdeal := .rfl

/-- The maps of finite adeles induced by embeddings of number fields compose as the embeddings
do. -/
@[simp]
lemma adeleMap_adeleMap [NumberField L] :
    ∀ x : 𝔸f K, adeleMap g (adeleMap f x) = adeleMap (g.comp f) x :=
  denseRange_algebraMap_finAdele.eq fun x : K ↦ by simp

@[simp]
lemma adeleMap_id : ∀ x : 𝔸f K, adeleMap (RingHom.id K) x = x :=
  denseRange_algebraMap_finAdele.eq fun x : K ↦ by simp

omit [NumberField K] in
/-- For an embedding `f: K →+* L`, every finite place of `K` has a place of `L` above it. -/
lemma FinPlace.comap_surjective : Function.Surjective (comap f) := by
  rintro ⟨p, p_prime, p_ne_bot⟩
  let : Algebra K L := f.toAlgebra
  obtain ⟨P, P_prime, P_over⟩ := p.nonempty_primesOver (S := 𝓞 L)
  exact ⟨⟨P, P_prime, Ideal.ne_bot_of_liesOver_of_ne_bot p_ne_bot P⟩,
    IsDedekindDomain.HeightOneSpectrum.ext P_over.over.symm⟩

variable [NumberField L]

open scoped Pointwise in
/-- In a Galois extension `L / K`, two finite places of `L` above the same place of `K` are
conjugate under the Galois group. -/
lemma FinPlace.exists_gal_comap_eq [Algebra K L] [IsGalois K L] {u v : FinPlace L}
    (h_below : u.below K = v.below K) : ∃ g : Gal(L/K), u.comap g = v := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(L/K), u.asIdeal = σ • v.asIdeal :=
    IsGaloisGroup.isInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 L) Gal(L/K) v.asIdeal u.asIdeal
      (congr_arg IsDedekindDomain.HeightOneSpectrum.asIdeal h_below.symm)
  use σ
  ext x
  rw [mem_comap, hσ]
  exact Ideal.smul_mem_pointwise_smul_iff

/-- A finite adele of `K` is integral if and only if its image in the finite adeles of `L` is. -/
@[simp]
lemma adeleMap_mem_Ô {x : 𝔸f K} : adeleMap f x ∈ Ô L ↔ x ∈ Ô K := by
  simp [mem_Ô, adeleMap_apply, (FinPlace.comap_surjective f).forall]

end New

end AdeleMap

/-! ## Complex conjugation of finite adeles -/

namespace New

open NumberField IsDedekindDomain IsCMField

variable {E : Type*} [Field E] [NumberField E] (w : FinPlace E) [IsCMField E]

instance : StarRing (𝔸f E) :=
  starRingOfInvolution (adeleMap (starRingEnd E)) fun x ↦ by
    have h_comp : (starRingEnd E).comp (starRingEnd E) = RingHom.id E := RingHom.ext star_star
    rw [adeleMap_adeleMap, h_comp, adeleMap_id]

/-- The component of `star x` at `w` is the conjugate of the component of `x` at `star w`. -/
@[simp]
lemma finAdele_star_apply (x : 𝔸f E) : star x w = conjLoc (star_star w) (x (star w)) := rfl

instance : ContinuousStar (𝔸f E) := ⟨continuous_adeleMap _⟩

/-- Complex conjugation of finite adeles extends that of `E`. -/
@[simp]
lemma star_algebraMap_finAdele (x : E) : star (x : 𝔸f E) = ↑(star x) :=
  adeleMap_algebraMap (starRingEnd E) x

/-- Complex conjugation of adeles extends that of `E` along the diagonal embedding. -/
@[simp]
lemma star_toAdele [PlaceEmbedding E] (x : E) : star (toAdele (x : E)) = ↑(star x) :=
  Prod.ext (funext fun w ↦ (map_star_complex (Φ w) x).symm) (star_algebraMap_finAdele x)

/-- The integral finite adeles are stable under complex conjugation. -/
lemma star_mem_Ô {x : 𝔸f E} (h_mem : x ∈ Ô E) : star x ∈ Ô E :=
  mem_Ô.2 fun w ↦ by simpa using mem_Ô.1 h_mem (star w)

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L)
  [IsCMField K] [IsCMField L]

/-- Complex conjugation of the finite adeles of a CM field is the map induced by that of the
field. -/
lemma star_eq_adeleMap (x : 𝔸f K) : star x = adeleMap (starRingEnd K) x := rfl

/-- For CM fields, the place below the conjugate of `u` is the conjugate of the place below `u`. -/
lemma below_star [Algebra K L] (u : FinPlace L) : (star u).below K = star (u.below K) := by
  ext x
  have h_star : RingOfIntegers.mapRingHom (algebraMap K L) (star x) =
      star (RingOfIntegers.mapRingHom (algebraMap K L) x) :=
    RingOfIntegers.ext (map_star_CM (algebraMap K L) x)
  simp [h_star]

/-- For CM fields, the map of finite adeles induced by an embedding commutes with complex
conjugation. -/
lemma adeleMap_star : ∀ x : 𝔸f K, adeleMap f (star x) = star (adeleMap f x) :=
  denseRange_algebraMap_finAdele.eq (by simp [map_star_CM])

end

end New

/-!
## Idempotents of sets of places and units of the integral adeles

`New.idem S` is the projection onto the coordinates in `S`.
-/

section AdeleIdempotent

open NumberField RestrictedProduct Valued StarSubsemiring Ideal

namespace New

variable {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x y : 𝔸f E) (w : FinPlace E)

/-! ### Components of finite adeles -/

@[simp]
lemma finAdele_add_apply : (x + y) w = x w + y w := rfl

@[simp]
lemma finAdele_sub_apply : (x - y) w = x w - y w := rfl

@[simp]
lemma finAdele_neg_apply : (-x) w = -x w := rfl

@[simp]
lemma finAdele_one_apply : (1 : 𝔸f E) w = 1 := rfl

@[simp]
lemma finAdele_pow_apply (k : ℕ) : (x ^ k) w = x w ^ k := rfl

@[simp]
lemma finAdele_natCast_apply (k : ℕ) : (k : 𝔸f E) w = k := rfl

@[simp]
lemma finAdele_zero_apply : (0 : 𝔸f E) w = 0 := rfl

/-- The component of the inverse of a finite idele is the inverse of its component, which is
nonzero. -/
lemma idele_inv_apply_and_ne_zero (x : (𝔸f E)ˣ) : x⁻¹.val w = (x.val w)⁻¹ ∧ x.val w ≠ 0 := by
  have h : x⁻¹.val w * x.val w = 1 := congrArg (fun z : 𝔸f E ↦ z w) x.inv_mul
  exact ⟨eq_inv_of_mul_eq_one_left h, right_ne_zero_of_mul_eq_one h⟩

/-! ### Idempotents, reduction and units -/

open scoped Classical in
/-- The finite adele with component 1 at the places in S and 0 at the other places. -/
noncomputable def idem : 𝔸f E := ⟨fun w ↦ if w ∈ S then 1 else 0, by simp [ite_mem]⟩

/-- Reduction at `w` of integral finite adeles extends reduction of algebraic integers
modulo `w`. -/
@[simp]
lemma reduceAt_algebraMap (x : 𝓞 E) :
    reduceAt w (algebraMap (𝓞 E) (Ô E) x) = algebraMap (𝓞 E) (ResField w) x := rfl

open scoped Classical in
@[local simp]
lemma idem_apply : idem S w = if w ∈ S then 1 else 0 := rfl

/-- The adele `idem S`, with components 1 and 0, is integral at every finite place. -/
@[simp]
lemma idem_mem_Ô : idem S ∈ Ô E := by
  classical
  refine mem_Ô.2 fun w ↦ ?_
  rw [idem_apply]
  split_ifs <;> simp

variable {S x w}

@[simp]
lemma idem_of_mem (hw : w ∈ S) : idem S w = 1 := by
  classical
  rw [idem_apply, ite_eq_left hw]

@[simp]
lemma idem_of_notMem (hw : w ∉ S) : idem S w = 0 := by
  classical
  rw [idem_apply, ite_eq_right hw]

variable (S x w)

open scoped Classical in
/-- Reduction at `w` sends `idem S` to 1 if `w` is in `S` and to 0 otherwise. -/
@[simp]
lemma reduceAt_idem : reduceAt w ⟨idem S, idem_mem_Ô S⟩ = if w ∈ S then 1 else 0 := by
  change IsLocalRing.residue (LocInt w) ⟨idem S w, mem_Ô.1 (idem_mem_Ô S) w⟩ = _
  split_ifs with hw
  · have h : (⟨idem S w, mem_Ô.1 (idem_mem_Ô S) w⟩ : LocInt w) = 1 := Subtype.ext (idem_of_mem hw)
    rw [h, map_one]
  · have h : (⟨idem S w, mem_Ô.1 (idem_mem_Ô S) w⟩ : LocInt w) = 0 :=
      Subtype.ext (idem_of_notMem hw)
    rw [h, map_zero]

lemma idem_mul_self : idem S * idem S = idem S := by
  refine RestrictedProduct.ext _ _ fun w ↦ ?_
  change idem S w * idem S w = idem S w
  by_cases hw : w ∈ S <;> simp [hw]

lemma idem_compl : idem Sᶜ = 1 - idem S := by
  refine RestrictedProduct.ext _ _ fun w ↦ ?_
  change idem Sᶜ w = 1 - idem S w
  by_cases hw : w ∈ S <;> simp [hw]

/-- For a finitely supported family of integers `d` there is a finite idele whose component at each
place `w` is the uniformiser at `w` to the power `-d w`. -/
lemma exists_idele_eq_uniformizer_zpow (d : FinPlace E → ℤ) (hd : d.HasFiniteSupport) :
    ∃ x : (𝔸f E)ˣ, ∀ w : FinPlace E, x.val w = ↑((uniformizer w)⁻¹ ^ d w) := by
  let t (w : FinPlace E) : (LocField w)ˣ := (uniformizer w)⁻¹ ^ d w
  have h_int : ∀ᶠ w : FinPlace E in .cofinite,
      (t w).val ∈ LocInt w ∧ ((t w)⁻¹).val ∈ LocInt w := by
    filter_upwards [hd.compl_mem_cofinite] with w hw
    simp only [t, Function.notMem_support.1 hw, zpow_zero, inv_one, Units.val_one]
    exact ⟨one_mem _, one_mem _⟩
  let y : 𝔸f E := ⟨fun w ↦ (t w).val, h_int.mono fun _ h ↦ h.1⟩
  let z : 𝔸f E := ⟨fun w ↦ ((t w)⁻¹).val, h_int.mono fun _ h ↦ h.2⟩
  have hyz : y * z = 1 := RestrictedProduct.ext _ _ fun w ↦ (t w).mul_inv
  exact ⟨⟨y, z, hyz, (mul_comm z y).trans hyz⟩, fun _ ↦ rfl⟩

variable {S x w}

/-- The product `idem S * x` is integral if and only if `x` is integral at every place in `S`. -/
lemma idem_mul_mem_Ô : idem S * x ∈ Ô E ↔ ∀ w ∈ S, v (x w) ≤ 1 := by
  refine mem_Ô.trans (forall_congr' fun w ↦ ?_)
  by_cases hw : w ∈ S <;> simp [hw]

/-- The reduction at `w` of an integral finite adele vanishes if and only if its component at `w`
has valuation less than 1. -/
@[simp]
lemma reduceAt_eq_zero {x : Ô E} : reduceAt w x = 0 ↔ v (x.val w) < 1 := by
  have h_residue : reduceAt w x = 0 ↔ v (x.val w - 0) < 1 := residue_eq_iff_valuation_sub_lt_one
  rwa [sub_zero] at h_residue

/-- An integral finite adele is a unit of `Ô E` if and only if every component has valuation 1. -/
@[simp]
lemma isUnit_Ô {x : Ô E} :
    IsUnit x ↔ ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), v (x.val w) = 1 := by
  constructor
  · intro h w
    obtain ⟨y, hy⟩ := h.exists_right_inv
    have h_w : x.val w * y.val w = 1 := congrArg (fun z : Ô E ↦ z.val w) hy
    refine le_antisymm (mem_Ô.1 x.2 w) ?_
    calc (1 : WithZero (Multiplicative ℤ)) = v (x.val w) * v (y.val w) := by
          rw [← map_mul, h_w, map_one]
      _ ≤ v (x.val w) * 1 := mul_le_mul' le_rfl (mem_Ô.1 y.2 w)
      _ = v (x.val w) := mul_one _
  · intro h
    have h_ne (w : FinPlace E) : x.val w ≠ 0 := fun h0 ↦ by
      have h1 := h w
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have h_inv (w : FinPlace E) : (x.val w)⁻¹ ∈ LocInt w := by
      rw [mem_LocInt, map_inv₀, h w, inv_one]
    let y : 𝔸f E := structureMap LocField (fun w ↦ LocInt w) .cofinite
      fun w ↦ ⟨(x.val w)⁻¹, h_inv w⟩
    have hy : y ∈ Ô E := mem_Ô.2 fun w ↦ h_inv w
    exact IsUnit.of_mul_eq_one (⟨y, hy⟩ : Ô E)
      (Subtype.ext (RestrictedProduct.ext _ _ fun w ↦ mul_inv_cancel₀ (h_ne w)))

variable [IsCMField E] (x : 𝔸f E) (w : FinPlace E)

noncomputable instance : StarRing (Ô E) := starRing ⟨_, star_mem_Ô⟩

/-! ### Complex conjugation -/

@[simp, norm_cast]
lemma coe_star_Ô (x : Ô E) : (star x : Ô E) = star x.val := rfl

/-- The valuation of a conjugate adele at a place is that of the adele at the conjugate place. -/
@[simp]
lemma v_star_apply : v (star x w) = v (x (star w)) := by simp

/-- Conjugate places have residue fields of the same order. -/
@[simp]
lemma q_star : (star w).q = w.q := by
  have h : w.asIdeal =
      Ideal.map ((starRingAut : 𝓞 E ≃+* 𝓞 E) : 𝓞 E →+* 𝓞 E) (star w).asIdeal :=
    (Ideal.map_comap_of_surjective (starRingEnd (𝓞 E)) starRingAut.surjective w.asIdeal).symm
  exact Nat.card_congr (Ideal.quotientEquiv (star w).asIdeal w.asIdeal starRingAut h).toEquiv

/-- Complex conjugation carries the idempotent of a set of places to that of its conjugate. -/
lemma star_idem (S : Set (FinPlace E)) : star (idem S : 𝔸f E) = idem (star ⁻¹' S) := by
  refine RestrictedProduct.ext _ _ fun w ↦ ?_
  change conjLoc (star_star w) ((idem S : 𝔸f E) (star w)) = (idem (star ⁻¹' S) : 𝔸f E) w
  by_cases hw : star w ∈ S
  · rw [idem_of_mem hw, idem_of_mem (show w ∈ star ⁻¹' S from hw), map_one]
  · rw [idem_of_notMem hw, idem_of_notMem (show w ∉ star ⁻¹' S from hw), map_zero]

/-- Complex conjugation carries the adele supported at `u` with component `x` to the adele supported
at `w = ū` with component the conjugate of `x`. -/
lemma star_singleAdele {u w : FinPlace E} (huw : star u = w) (x : LocField u) :
    star (singleAdele u x) = singleAdele w (conjLoc huw x) := by
  obtain rfl : star w = u := by rw [← huw, star_star]
  ext v
  obtain rfl | hv := eq_or_ne v w
  · simp
  · simp [hv, star_injective.ne hv]

end New

end AdeleIdempotent

/-!
## Base change of finite adeles and Galois descent

`(a i) ↦ ∑ a i • b i` is a change of coordinates. Its inverse has bounded denominators: the
coordinates of an integral adele of `L` become integral after multiplication by one `N`.
-/

section AdeleBaseChange

open Algebra Module Basis IsTopologicalAddGroup NumberField

namespace New

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The map of finite adeles induced by an embedding of number fields is injective. -/
lemma adeleMap_injective (f : K →+* L) : Function.Injective (adeleMap f) := by
  intro x y hxy
  ext1 u
  obtain ⟨w, hw⟩ := FinPlace.comap_surjective f u
  have h_w : adeleMap f x w = adeleMap f y w := by rw [hxy]
  rw [adeleMap_apply f hw, adeleMap_apply f hw] at h_w
  exact (locMap f hw).injective h_w

variable [Algebra K L] {ι : Type*} [Fintype ι] (b : Basis ι K L)

/-- The finite adeles `𝔸f L` are an algebra over `𝔸f K`, via the inclusion `finAdeleIncl K L`. -/
instance (priority := low) adeleAlgebra : Algebra (𝔸f K) (𝔸f L) := (finAdeleIncl K L).toAlgebra

@[local simp]
lemma algebraMap_eq_finAdeleIncl : algebraMap (𝔸f K) (𝔸f L) = finAdeleIncl K L := rfl

/-- For a finite basis b of L over K, the linear map sending a family (a_i) of finite adeles of
K to the finite adele ∑ a_i b_i of L. -/
abbrev adeleCombination : (ι → 𝔸f K) →ₗ[𝔸f K] 𝔸f L :=
  Fintype.linearCombination (𝔸f K) ((↑) ∘ b : ι → 𝔸f L)

/-- On the coordinates of `x : L` in the basis `b`, `New.adeleCombination` returns `x`. -/
lemma adeleCombination_repr (x : L) :
    adeleCombination b (Pi.map (fun _ : ι ↦ ((↑) : K → 𝔸f K)) (b.repr x)) = (x : 𝔸f L) := by
  have h_term (i : ι) : (b.repr x i : 𝔸f K) • (b i : 𝔸f L) =
      algebraMap L (𝔸f L) (b.repr x i • b i) := by
    rw [Algebra.smul_def (b.repr x i) (b i), map_mul, Algebra.smul_def, algebraMap_eq_finAdeleIncl]
    exact congrArg (· * _) (adeleMap_algebraMap (algebraMap K L) _)
  conv_rhs => rw [← b.sum_repr x, map_sum]
  rw [Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h_term i

lemma continuous_adeleCombination : Continuous (adeleCombination b) := by
  change Continuous fun a : ι → 𝔸f K ↦ ∑ i : ι, finAdeleIncl K L (a i) * (b i : 𝔸f L)
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_adeleMap _).comp (continuous_apply i)).mul_const _

/-- A closed condition on coordinates that holds for those elements of `L` whose coordinates
satisfy an open condition holds on the whole open set. -/
lemma subset_of_forall_coords {O T : Set (ι → 𝔸f K)} (hO : IsOpen O) (hT : IsClosed T)
    (h : ∀ x : L, Pi.map (fun _ : ι ↦ ((↑) : K → 𝔸f K)) (b.repr x) ∈ O →
      Pi.map (fun _ : ι ↦ ((↑) : K → 𝔸f K)) (b.repr x) ∈ T) : O ⊆ T := by
  have h_dense : DenseRange (Pi.map fun _ : ι ↦ ((↑) : K → 𝔸f K)) :=
    DenseRange.piMap fun _ ↦ denseRange_algebraMap_finAdele
  refine (Dense.open_subset_closure_inter h_dense hO).trans (closure_minimal ?_ hT)
  rintro _ ⟨hy, c, rfl⟩
  obtain ⟨x, rfl⟩ := b.equivFun.surjective c
  exact h x hy

/-- Let `b.traceDual` be the dual basis for the trace form, and let `U` be a closed set of finite
adeles of `K` containing `N * Ô K`. If `(∑ a j • b j) * (b.traceDual i / N)` is integral, then
`a i ∈ U`. -/
lemma apply_mem_of_adeleCombination_mul_traceDual_mem_Ô [DecidableEq ι] {U : Set (𝔸f K)}
    (hU : IsClosed U) {N : ℕ} (hN : N ≠ 0) (h_sub : ∀ x ∈ Ô K, (N : 𝔸f K) * x ∈ U)
    (i : ι) (a : ι → 𝔸f K)
    (ha_int : adeleCombination b a * algebraMap L (𝔸f L) (b.traceDual i / N) ∈ Ô L) : a i ∈ U := by
  refine subset_of_forall_coords b (T := {a | a i ∈ U})
    (isOpen_Ô.preimage ((continuous_adeleCombination b).mul_const
      (algebraMap L (𝔸f L) (b.traceDual i / N))))
    (hU.preimage (continuous_apply i)) (fun x hx ↦ ?_) ha_int
  change adeleCombination b _ * _ ∈ Ô L at hx
  rw [adeleCombination_repr, ← map_mul, algebraMap_mem_Ô] at hx
  have h_coord : b.repr x i = trace K L (x * b.traceDual i) := by
    have h := b.traceDual.traceDual_repr_apply x i
    rwa [b.traceDual_traceDual, traceForm_apply] at h
  have h_scale : x * (b.traceDual i / N) = (N : K)⁻¹ • (x * b.traceDual i) := by
    rw [Algebra.smul_def, map_inv₀, map_natCast]
    ring
  have h_trace : b.repr x i = N * trace K L (x * (b.traceDual i / N)) := by
    rw [h_scale, map_smul, smul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hN), h_coord]
  have h_mem := h_sub _ (algebraMap_mem_Ô.2 (isIntegral_trace (L := K) hx))
  change algebraMap K (𝔸f K) (b.repr x i) ∈ U
  rw [h_trace, map_mul, map_natCast]
  exact h_mem

/-- The inverse of the change of coordinates has bounded denominators. -/
lemma exists_natCast_mul_coord_mem_Ô :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ a : ι → 𝔸f K, adeleCombination b a ∈ Ô L →
      ∀ i, (N : 𝔸f K) * a i ∈ Ô K := by
  classical
  obtain ⟨N, hN, h_dual⟩ := exists_forall_mul_mem_Ô fun i ↦ algebraMap L (𝔸f L) (b.traceDual i)
  have h_int (i : ι) : IsIntegral ℤ ((N : L) * b.traceDual i) := by
    refine algebraMap_mem_Ô.1 ?_
    rw [map_mul, map_natCast]
    exact h_dual i
  refine ⟨N, hN, fun a ha ↦ ?_⟩
  have h_closed : IsClosed {a : ι → 𝔸f K | ∀ i, (N : 𝔸f K) * a i ∈ Ô K} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦
      isCompact_Ô.isClosed.preimage (continuous_const.mul (continuous_apply i))
  refine subset_of_forall_coords b (isOpen_Ô.preimage (continuous_adeleCombination b)) h_closed
    (fun x hx ↦ ?_) ha
  intro i
  change adeleCombination b _ ∈ Ô L at hx
  rw [adeleCombination_repr, algebraMap_mem_Ô] at hx
  have h_coord : b.repr x i = trace K L (x * b.traceDual i) := by
    have h := b.traceDual.traceDual_repr_apply x i
    rwa [b.traceDual_traceDual, traceForm_apply] at h
  have h_trace : (N : K) * b.repr x i = trace K L (x * ((N : L) * b.traceDual i)) := by
    rw [h_coord, mul_left_comm, ← nsmul_eq_mul (N : ℕ) (x * _), map_nsmul, nsmul_eq_mul]
  change (N : 𝔸f K) * algebraMap K (𝔸f K) (b.repr x i) ∈ Ô K
  rw [← map_natCast (algebraMap K (𝔸f K)), ← map_mul, h_trace]
  exact algebraMap_mem_Ô.2 (isIntegral_trace (hx.mul (h_int i)))

/-- For a finite basis `b` of `L / K`, the topology on families of finite adeles of `K` is induced
from the finite adeles of `L` by `adeleCombination b`. -/
lemma isInducing_adeleCombination : Topology.IsInducing (adeleCombination b) := by
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2
    (le_antisymm ((continuous_adeleCombination b).tendsto' 0 0 (map_zero _)).le_comap ?_)
  obtain ⟨N, hN, h_bound⟩ := exists_natCast_mul_coord_mem_Ô b
  rw [nhds_pi, Filter.le_pi]
  intro i U hU
  obtain ⟨M, hM, hMU⟩ := mem_nhds_zero_finAdele_iff.1 hU
  obtain ⟨c, hc⟩ := isUnit_natCast_finAdele (E := K) (mul_ne_zero hM hN)
  refine Filter.mem_map.2 (Filter.mem_comap.2 ⟨{z | finAdeleIncl K L ↑c⁻¹ * z ∈ Ô L},
    (isOpen_Ô.preimage (continuous_const_mul (finAdeleIncl K L ↑c⁻¹))).mem_nhds (by simp),
    fun a ha ↦ ?_⟩)
  have h_int : adeleCombination b ((↑c⁻¹ : 𝔸f K) • a) ∈ Ô L := by
    rw [map_smul, Algebra.smul_def]
    exact ha
  have h_coord : (N : 𝔸f K) * (↑c⁻¹ * a i) ∈ Ô K := h_bound _ h_int i
  have h_eq : (M : 𝔸f K) * ((N : 𝔸f K) * (↑c⁻¹ * a i)) = a i := by
    rw [← mul_assoc, ← Nat.cast_mul, ← hc, Units.mul_inv_cancel_left]
  change a i ∈ U
  rw [← h_eq]
  exact hMU _ h_coord

/-- For a finite basis `b` of `L` over `K`, the map `(a i) ↦ ∑ a i • b i` from families of finite
adeles of `K` to the finite adeles of `L` is a homeomorphism: base change. -/
lemma isHomeomorph_adeleCombination : IsHomeomorph (adeleCombination b) := by
  have h_ind : Topology.IsInducing (adeleCombination b) := isInducing_adeleCombination b
  -- the image of a box of coordinates is compact and contains a dense subset of `Ô L`
  have h_Ô (z : 𝔸f L) (hz : z ∈ Ô L) : z ∈ Set.range (adeleCombination b) := by
    obtain ⟨N, hN, h_bound⟩ := exists_natCast_mul_coord_mem_Ô b
    obtain ⟨u, hu⟩ := isUnit_natCast_finAdele (E := K) hN
    have : CompactSpace (Ô K) := isCompact_iff_compactSpace.1 isCompact_Ô
    let box (t : ι → Ô K) : ι → 𝔸f K := fun i ↦ ↑u⁻¹ * (t i : 𝔸f K)
    have h_box : Continuous box := continuous_pi fun i ↦
      continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
    have h_closed : IsClosed (Set.range fun t ↦ adeleCombination b (box t)) :=
      (isCompact_range ((continuous_adeleCombination b).comp h_box)).isClosed
    have h_sub : Set.range (fun t ↦ adeleCombination b (box t)) ⊆
        Set.range (adeleCombination b) := Set.range_subset_iff.2 fun t ↦ ⟨box t, rfl⟩
    have h_maps : Set.MapsTo (fun t : Ô L ↦ (t : 𝔸f L)) (Set.range (algebraMap (𝓞 L) (Ô L)))
        (Set.range fun t ↦ adeleCombination b (box t)) := by
      rintro _ ⟨β, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a : ι → 𝔸f K,
          Pi.map (fun _ : ι ↦ ((↑) : K → 𝔸f K)) (b.repr (β : L)) = a := ⟨_, rfl⟩
      have h_comb : adeleCombination b a = ((β : L) : 𝔸f L) := by
        rw [← ha, adeleCombination_repr]
      have h_int := h_bound a (by rw [h_comb]; exact coe_mem_Ô β)
      have h_back : box (fun i ↦ ⟨_, h_int i⟩) = a := funext fun i ↦ by
        change ↑u⁻¹ * ((N : 𝔸f K) * a i) = a i
        rw [← hu, Units.inv_mul_cancel_left]
      exact ⟨fun i ↦ ⟨_, h_int i⟩, (congrArg (adeleCombination b) h_back).trans h_comb⟩
    have h := map_mem_closure continuous_subtype_val (denseRange_algebraMap_Ô ⟨z, hz⟩) h_maps
    rw [h_closed.closure_eq] at h
    exact h_sub h
  have h_surj : Function.Surjective (adeleCombination b) := fun y ↦ by
    obtain ⟨x, hx⟩ := exists_sub_mem_Ô y
    obtain ⟨a, ha⟩ := h_Ô _ hx
    refine ⟨a + Pi.map (fun _ : ι ↦ ((↑) : K → 𝔸f K)) (b.repr x), ?_⟩
    rw [map_add, ha, adeleCombination_repr, sub_add_cancel]
  exact isHomeomorph_iff_isEmbedding_surjective.2 ⟨⟨h_ind, h_ind.injective⟩, h_surj⟩

/-- A finite basis of L over K, viewed as a basis of the finite adeles of L over the finite
adeles of K. -/
def adeleBasis : Basis ι (𝔸f K) (𝔸f L) :=
  ofEquivFun
    (LinearEquiv.ofBijective (adeleCombination b) (isHomeomorph_adeleCombination b).bijective).symm

/-- For `L / K` Galois, the sum of the Galois conjugates of an adele of `L` comes from `K`. -/
lemma sum_adeleMap_mem_range [IsGalois K L] (z : 𝔸f L) :
    ∑ σ : Gal(L/K), adeleMap (σ : L →+* L) z ∈ (finAdeleIncl K L).range := by
  have h_fix (σ : Gal(L/K)) : (σ : L →+* L).comp (algebraMap K L) = algebraMap K L :=
    RingHom.ext σ.commutes
  let e : Basis (Fin (finrank K L)) K L := finBasis K L
  obtain ⟨a, ha⟩ := (isHomeomorph_adeleCombination e).surjective z
  have h_z : ∑ i, finAdeleIncl K L (a i) * (e i : 𝔸f L) = z := by
    rw [← ha, Fintype.linearCombination_apply]
    rfl
  have h_conj (σ : Gal(L/K)) : adeleMap (σ : L →+* L) z =
      ∑ i, finAdeleIncl K L (a i) * ((σ (e i) : L) : 𝔸f L) := by
    rw [← h_z, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, adeleMap_adeleMap, h_fix]
    exact congrArg (_ * ·) (adeleMap_algebraMap (σ : L →+* L) (e i))
  have h_tr (i : Fin (finrank K L)) :
      finAdeleIncl K L (algebraMap K (𝔸f K) (trace K L (e i))) =
        ∑ σ : Gal(L/K), ((σ (e i) : L) : 𝔸f L) := by
    rw [← map_sum (algebraMap L (𝔸f L)), ← trace_eq_sum_automorphisms]
    exact adeleMap_algebraMap (algebraMap K L) _
  refine ⟨∑ i, a i * algebraMap K (𝔸f K) (trace K L (e i)), ?_⟩
  simp only [h_conj]
  rw [Finset.sum_comm, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, h_tr, Finset.mul_sum]

/-- For `L / K` Galois, a finite adele of `L` comes from one of `K` if and only if it is fixed by
the action of the Galois group on finite adeles. -/
lemma mem_range_finAdeleIncl_iff [IsGalois K L] {y : 𝔸f L} :
    y ∈ (finAdeleIncl K L).range ↔ ∀ σ : Gal(L/K), adeleMap σ y = y := by
  have h_fix (σ : Gal(L/K)) : (σ : L →+* L).comp (algebraMap K L) = algebraMap K L :=
    RingHom.ext σ.commutes
  refine ⟨fun ⟨x, hx⟩ σ ↦ by rw [← hx, adeleMap_adeleMap, h_fix], fun hy ↦ ?_⟩
  -- average `y c`, where `c` has trace one
  obtain ⟨c, hc⟩ := trace_surjective K L 1
  have h_avg : ∑ σ : Gal(L/K), adeleMap (σ : L →+* L) (y * (c : 𝔸f L)) = y := by
    have h_term (σ : Gal(L/K)) :
        adeleMap (σ : L →+* L) (y * (c : 𝔸f L)) = y * ((σ c : L) : 𝔸f L) := by
      rw [map_mul, hy σ]
      exact congrArg (y * ·) (adeleMap_algebraMap (σ : L →+* L) c)
    simp only [h_term]
    rw [← Finset.mul_sum,
      ← map_sum (algebraMap L (𝔸f L)), ← trace_eq_sum_automorphisms, hc, map_one, map_one, mul_one]
  rw [← h_avg]
  exact sum_adeleMap_mem_range _

end New

end AdeleBaseChange

end
