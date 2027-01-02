import Lib.Adelic.Adeles.Basic
import Lib.Adelic.QuotientMeasure.Basic
import Lib.General.Groups.CongruenceSubgroups

/-!
# The additive character, Haar measures and the rational lattice in the adeles

Model. Every finite adele is a rational number of `E` plus an integral adele, `x = a + o`; the
additive character is `ψf x = exp (2πi Tr a)`, independent of the choice because the trace of an
algebraic integer is an integer. `E` in `ℂ^places × 𝔸f` is tiled by a half-open parallelepiped (spanned
by a `ℤ`-basis, coordinates in `[0,1)`) times `Ô`; its volume is `|det| · volÔ = 1`. Vectors and
matrices over `E` are tiled by products of this box. Discreteness is a packing count: disjoint
translates of the box that meet a compact set have bounded total volume.
-/

noncomputable section

/-! ## A box fundamental domain for a number field acting on a product -/

section FundamentalDomain

open MeasureTheory NumberField mixedEmbedding ZSpan nonZeroDivisors

open scoped Classical in
/-- `j : I →+ V × W`; the second component lies in `O` exactly on the fractional ideal `J`, second
components together with `O` exhaust `W`, and the first component is the Minkowski embedding followed
by a volume-preserving linear map `e`. Then there is a bounded measurable `F ⊆ V` of volume
`N(J) 2^(-r₂) √|disc I|` with `F ×ˢ O` a fundamental domain for `I`. -/
lemma New.exists_fundDomain_prod {I V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasureSpace V] [BorelSpace V] [AddCommGroup W] [Field I] [NumberField I] (j : I →+ V × W)
    (O : AddSubgroup W) (J : (FractionalIdeal (𝓞 I)⁰ I)ˣ) (hO : ∀ a : I, (j a).2 ∈ O ↔ a ∈ J.val)
    (h_approx : ∀ w : W, ∃ a : I, w - (j a).2 ∈ O)
    (e : mixedSpace I ≃ₗ[ℝ] V) (he : MeasurePreserving e)
    (h_emb : ∀ a : I, e (mixedEmbedding I a) = (j a).1) :
    ∃ F : Set V,
      MeasurableSet F ∧
      Bornology.IsBounded F ∧
      volume F =
        ENNReal.ofReal J.val.absNorm * (2⁻¹ ^ InfinitePlace.nrComplexPlaces I * ‖discr I‖₊.sqrt) ∧
      ∀ x : V × W, ∃! a : I, j a + x ∈ F ×ˢ O := by
  -- the real basis of `V` given by a `ℤ`-basis of `J`; `F` is its half-open parallelepiped
  let b : Module.Basis (Module.Free.ChooseBasisIndex ℤ J) ℝ V :=
    (fractionalIdealLatticeBasis I J).map e
  -- the element of `J` with integer coordinates `z`
  let lift (z : Module.Free.ChooseBasisIndex ℤ J → ℤ) : I :=
    ∑ i, z i • basisOfFractionalIdeal I J i
  have h_mem (z : Module.Free.ChooseBasisIndex ℤ J → ℤ) : lift z ∈ J.val :=
    (mem_span_basisOfFractionalIdeal I).1 <| Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_surj (c : I) (hc : c ∈ J.val) : ∃ z, lift z = c :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((mem_span_basisOfFractionalIdeal I).2 hc)
  have h_fst (z : Module.Free.ChooseBasisIndex ℤ J → ℤ) :
      (j (lift z)).1 = ∑ i, (z i : ℝ) • b i := by
    rw [← h_emb]
    simp [lift, b, map_sum, map_zsmul, Int.cast_smul_eq_zsmul, fractionalIdealLatticeBasis_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← zsmul_eq_mul, map_zsmul]
  -- translating by `lift z` adds `z` to the coordinates
  have h_coord (z : Module.Free.ChooseBasisIndex ℤ J → ℤ) (v : V)
      (i : Module.Free.ChooseBasisIndex ℤ J) :
      b.repr ((j (lift z)).1 + v) i = z i + b.repr v i := by
    rw [h_fst, map_add, Finsupp.add_apply, b.repr_sum_self]
  -- exactly one translate by `J` has all coordinates in `[0, 1)`: subtract the integer parts
  have h_floor (v : V) : ∃! c : I, c ∈ J.val ∧ (j c).1 + v ∈ fundamentalDomain b := by
    refine ⟨lift fun i ↦ -⌊b.repr v i⌋, ⟨h_mem _, fun i ↦ ?_⟩, ?_⟩
    · rw [h_coord, Int.cast_neg, neg_add_eq_sub]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · rintro c ⟨hc, h_box⟩
      obtain ⟨z, rfl⟩ := h_surj c hc
      refine congrArg lift (funext fun i ↦ ?_)
      have h := h_box i
      rw [h_coord] at h
      have h_zero : ⌊(z i : ℝ) + b.repr v i⌋ = 0 := Int.floor_eq_zero_iff.2 h
      rw [Int.floor_intCast_add] at h_zero
      omega
  refine ⟨fundamentalDomain b, fundamentalDomain_measurableSet b, fundamentalDomain_isBounded b,
    ?_, fun x ↦ ?_⟩
  · have h_pre : e ⁻¹' fundamentalDomain b =
        fundamentalDomain (fractionalIdealLatticeBasis I J) := by
      ext v
      simp [b, ZSpan.mem_fundamentalDomain]
    rw [← he.measure_preimage (fundamentalDomain_measurableSet b).nullMeasurableSet, h_pre,
      volume_fundamentalDomain_fractionalIdealLatticeBasis, volume_fundamentalDomain_latticeBasis]
  · -- glue: a first translation puts the second component in `O`, the rest is done inside `J`
    obtain ⟨a₀, ha₀⟩ := h_approx x.2
    have key (c : I) : j (c - a₀) + x ∈ fundamentalDomain b ×ˢ (O : Set W) ↔
        c ∈ J.val ∧ (j c).1 + (x - j a₀).1 ∈ fundamentalDomain b := by
      have h_sum : j (c - a₀) + x = j c + (x - j a₀) := by rw [map_sub]; abel
      rw [h_sum, Set.mem_prod, Prod.fst_add, Prod.snd_add, Prod.snd_sub, SetLike.mem_coe,
        O.add_mem_cancel_right ha₀, hO, and_comm]
    obtain ⟨c, hc, h_uni⟩ := h_floor (x - j a₀).1
    refine ⟨c - a₀, (key c).2 hc, fun a ha ↦ ?_⟩
    exact eq_sub_of_add_eq (h_uni (a + a₀) ((key _).1 (by rwa [add_sub_cancel_right])))

end FundamentalDomain

/-! ## The standard additive character and the Haar measures on adeles -/

section AdditiveCharDefs

open NumberField MeasureTheory Measure FourierTransform AddChar QuotientAddGroup

namespace New

variable (E : Type*) [Field E] [NumberField E]

/-- `𝐞 t = exp (2πi t)` is trivial exactly at the integers. -/
lemma fourierChar_eq_one_iff {t : ℝ} : 𝐞 t = 1 ↔ ∃ n : ℤ, t = n :=
  Circle.exp_eq_one.trans (by field_simp)

/-- `2^{r₂}/√|disc E|`: the mass of `Ô E` for which `𝔸 E / E` has volume one (`E` totally
complex). -/
def volÔ : NNReal := 2 ^ InfinitePlace.nrComplexPlaces E / ‖NumberField.discr E‖₊.sqrt

/-- Every class of finite adeles modulo `Ô` contains an element of `E`. -/
lemma mk_algebraMap_surjective :
    Function.Surjective ((mk' (Ô E).toAddSubgroup).comp (algebraMap E (𝔸f E) : E →+ 𝔸f E)) := by
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    obtain ⟨a, ha⟩ := exists_sub_mem_Ô x
    refine ⟨a, (QuotientAddGroup.eq (s := (Ô E).toAddSubgroup)).2 ?_⟩
    rw [neg_add_eq_sub]
    exact ha

/-- For an algebraic integer `a`, `𝐞 (tr a) = 1`, the trace being a rational integer. -/
lemma fourierChar_trace_eq_one {a : E} (ha : IsIntegral ℤ a) : 𝐞 (Algebra.trace ℚ E a) = 1 := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace (L := ℚ) (F := E) ha)
  exact fourierChar_eq_one_iff.2 ⟨n, by rw [← hn]; simp⟩

/-- The value `𝐞 (tr a)` depends only on the class of the finite adele that `a` approximates. -/
lemma fourierChar_trace_eq_of_sub_mem {x : 𝔸f E} {a b : E} (ha : x - algebraMap E (𝔸f E) a ∈ Ô E)
    (hb : x - algebraMap E (𝔸f E) b ∈ Ô E) :
    𝐞 (Algebra.trace ℚ E a) = 𝐞 (Algebra.trace ℚ E b) := by
  have h_int : IsIntegral ℤ (a - b) := by
    rw [← algebraMap_mem_Ô]
    change algebraMap E (𝔸f E) (a - b) ∈ Ô E
    rw [map_sub, ← sub_sub_sub_cancel_left (algebraMap E (𝔸f E) b) (algebraMap E (𝔸f E) a) x]
    exact sub_mem hb ha
  conv_lhs => rw [← add_sub_cancel b a, map_add, Rat.cast_add, AddChar.map_add_eq_mul,
    fourierChar_trace_eq_one E h_int, mul_one]

/-- The rational part of a finite adele: an element of `E` differing from it by an integral adele. -/
def ratPart (x : 𝔸f E) : E := (exists_sub_mem_Ô x).choose

lemma sub_ratPart_mem (x : 𝔸f E) : x - algebraMap E (𝔸f E) (ratPart E x) ∈ Ô E :=
  (exists_sub_mem_Ô x).choose_spec

/-- The standard additive character of the finite adeles: `exp (2πi Tr_{E/ℚ} a)` for any `a ∈ E`
with `x - a` integral. -/
def ψf : AddChar (𝔸f E) Circle where
  toFun x := 𝐞 (Algebra.trace ℚ E (ratPart E x))
  map_zero_eq_one' := by
    rw [fourierChar_trace_eq_of_sub_mem E (sub_ratPart_mem E 0) (b := 0) (by simp)]
    simp
  map_add_eq_mul' x y := by
    have h : x + y - algebraMap E (𝔸f E) (ratPart E x + ratPart E y) ∈ Ô E := by
      rw [map_add, add_sub_add_comm]
      exact add_mem (sub_ratPart_mem E x) (sub_ratPart_mem E y)
    rw [fourierChar_trace_eq_of_sub_mem E (sub_ratPart_mem E (x + y)) h, map_add, Rat.cast_add,
      AddChar.map_add_eq_mul]

/-- `ψf` computed with any rational approximation. -/
lemma ψf_eq_of_sub_mem {x : 𝔸f E} {a : E} (h : x - algebraMap E (𝔸f E) a ∈ Ô E) :
    ψf E x = 𝐞 (Algebra.trace ℚ E a) :=
  fourierChar_trace_eq_of_sub_mem E (sub_ratPart_mem E x) h

/-- The real phase at infinity, `-∑_w 2 re x_w`. -/
def infPhase : 𝔸 E →+ ℝ where
  toFun x := -∑ w : InfinitePlace E, 2 * (x.1 w).re
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Pi.add_apply, Complex.add_re, mul_add, Finset.sum_add_distrib,
      neg_add]

/-- The standard additive character of `𝔸 E`:
`exp (-2πi ∑_w 2 re x_w) · ψf (finite part)`. -/
def stdAddChar : AddChar (𝔸 E) Circle :=
  Real.fourierChar.compAddMonoidHom (infPhase E) *
    (ψf E).compAddMonoidHom (AddMonoidHom.snd _ _)

variable {E} {n : Type*} (w : FinPlace E) [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

instance : PolishSpace (U J) where

instance : LocallyCompactSpace (U J) := inferInstance

/-- Haar measure on `E_w` with mass one on the local integers. -/
instance : MeasureSpace (LocField w) where
  volume :=
    addHaarMeasure ⟨⟨LocInt w, isCompact_LocInt w⟩,
      ⟨0, mem_interior.2 ⟨LocInt w, subset_rfl, Valued.isOpen_integer (LocField w),
        zero_mem (LocInt w).toSubring⟩⟩⟩

instance : IsAddHaarMeasure (volume (α := LocField w)) := isAddHaarMeasure_addHaarMeasure _

@[simp]
lemma volume_LocInt : volume (LocInt w : Set (LocField w)) = 1 := addHaarMeasure_self

@[simp]
lemma volÔ_ne_zero : volÔ E ≠ 0 :=
  div_ne_zero (pow_ne_zero _ two_ne_zero)
    (NNReal.sqrt_eq_zero.not.2 (nnnorm_ne_zero_iff.2 (NumberField.discr_ne_zero E)))

/-- `Ô E` as a compact set with non-empty interior. -/
def compactÔ (E : Type*) [Field E] [NumberField E] : TopologicalSpace.PositiveCompacts (𝔸f E) :=
  ⟨⟨Ô E, isCompact_Ô⟩, ⟨0, by rw [isOpen_Ô.interior_eq]; exact zero_mem _⟩⟩

/-- Haar measure on the finite adeles with `Ô E` of mass `volÔ E`. -/
instance : MeasureSpace (𝔸f E) where
  volume := volÔ E • addHaarMeasure (compactÔ E)

instance : IsAddHaarMeasure (volume (α := 𝔸f E)) := .nnreal_smul _ volÔ_ne_zero

@[simp]
lemma volume_Ô : volume (Ô E : Set (𝔸f E)) = volÔ E := by
  have h : addHaarMeasure (compactÔ E) (Ô E : Set (𝔸f E)) = 1 := addHaarMeasure_self
  change (volÔ E : ENNReal) * addHaarMeasure (compactÔ E) (Ô E : Set (𝔸f E)) = volÔ E
  rw [h, mul_one]

/-- On `E` the finite character is `exp (2πi Tr a)`. -/
lemma ψf_coe (a : E) : ψf E a = 𝐞 (Algebra.trace ℚ E a) :=
  ψf_eq_of_sub_mem E (by rw [sub_self]; exact zero_mem _)

/-- `ψf` is trivial on the integral finite adeles. -/
lemma ψf_eq_one_of_mem {x : 𝔸f E} (h : x ∈ Ô E) : ψf E x = 1 := by
  rw [ψf_eq_of_sub_mem E (a := 0) (by rwa [map_zero, sub_zero])]
  simp

instance : SigmaFinite (volume (α := 𝔸f E)) := inferInstance

deriving instance SecondCountableTopology, T2Space for 𝔸f E, 𝔸 E

deriving instance PolishSpace, LocallyCompactSpace, BorelSpace, IsTopologicalRing,
  MeasurableSingletonClass for 𝔸 E

instance : SigmaFinite (volume (α := 𝔸 E)) := inferInstance

instance isAddHaarMeasure_𝔸 : IsAddHaarMeasure (volume (α := 𝔸 E)) :=
  prod.instIsAddHaarMeasure volume volume

end New

end AdditiveCharDefs

/-! ## Rational points as a lattice of covolume one -/

section RationalLattice

open NumberField MeasureTheory InfinitePlace IsTotallyComplex Metric Matrix QuotientAddGroup
open scoped Pointwise

namespace New

/-- A complex embedding is the chosen one of its place or its conjugate. -/
lemma Φ_mk_eq_or_star_eq {E : Type*} [Field E] [PlaceEmbedding E] (φ : E →+* ℂ) :
    Φ (InfinitePlace.mk φ) = φ ∨ star (Φ (InfinitePlace.mk φ)) = φ :=
  mk_eq_iff.mp (mk_Φ _)

variable (E : Type*) [Field E] [PlaceEmbedding E] [NumberField E] (m n : Type*)
  {B I : Type*} [AddCommGroup B] [AddCommGroup I] [TopologicalSpace B]
  (f : I →+ B) (C : Set B) [MeasureSpace B]

/-- The diagonal image of `E` in its adeles. -/
def ratAdeles : AddSubgroup (𝔸 E) := (toAdele (E := E)).toAddMonoidHom.range

/-- The diagonal image of `E^n`. -/
def ratVectors : AddSubgroup (n → 𝔸 E) := ((toAdele (E := E)).toAddMonoidHom.compLeft n).range

/-- The diagonal image of the `m × n` matrices over `E`. -/
def ratMatrices : AddSubgroup (Matrix m n (𝔸 E)) :=
  (toAdele (E := E)).toAddMonoidHom.mapMatrix (m := m) (n := n).range

/-- `C` is compact and contains a measurable fundamental domain of volume one for `f : I →+ B`. -/
def HasFundDomain : Prop :=
  IsCompact C ∧ ∃ D ⊆ C, MeasurableSet D ∧ volume D = 1 ∧ ∀ x : B, ∃! a : I, f a + x ∈ D

/-- A lattice of covolume one: discrete, with compact quotient of quotient measure one, and one
compact set meeting every coset. -/
class IsCovolOneLattice (Λ : AddSubgroup B) extends DiscreteTopology Λ, CompactSpace (B ⧸ Λ),
  IsProbabilityMeasure Λ.quotMeasure where
  /-- Some compact set meets every coset of `Λ`. -/
  exists_compact_cover (Λ) : Λ.IsCocompact

variable {E m n f C}

lemma mem_ratVectors {x : n → 𝔸 E} : x ∈ ratVectors E n ↔ ∀ i : n, x i ∈ ratAdeles E := by
  constructor
  · rintro ⟨ξ, rfl⟩ i
    exact ⟨ξ i, rfl⟩
  · intro h
    choose ξ hξ using h
    exact ⟨ξ, funext hξ⟩

lemma mem_ratMatrices {x : Matrix m n (𝔸 E)} :
    x ∈ ratMatrices E m n ↔ ∀ (i : m) (j : n), x i j ∈ ratAdeles E := by
  constructor
  · rintro ⟨A, rfl⟩ i j
    exact ⟨A i j, rfl⟩
  · intro h
    choose A hA using h
    exact ⟨Matrix.of A, Matrix.ext hA⟩

@[simp, grind .]
lemma toAdele_half_add_half : toAdele (2⁻¹ : E) + toAdele (2⁻¹ : E) = 1 := by
  have h : (2⁻¹ : E) + 2⁻¹ = 1 := by
    rw [← two_mul]
    exact mul_inv_cancel₀ two_ne_zero
  rw [← map_add, h, map_one]

@[grind .]
lemma toAdele_inv_mul_cancel {x : E} (hx : x ≠ 0) : toAdele x⁻¹ * toAdele x = 1 := by
  rw [← map_mul, inv_mul_cancel₀ hx, map_one]

variable [IsTotallyComplex E] [Fintype n] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [LocallyCompactSpace B]
  [(volume (α := B)).IsAddHaarMeasure]

/-! ### From a fundamental domain to a lattice -/

omit [T2Space B] in
/-- A power of a box is a box for the power of the lattice. -/
lemma HasFundDomain.pi (h : HasFundDomain f C) :
    HasFundDomain (f.compLeft n) (Set.pi Set.univ fun _ : n ↦ C) := by
  obtain ⟨hC, D, hDC, hD_meas, hD_vol, h_uniq⟩ := h
  refine ⟨isCompact_univ_pi fun _ ↦ hC, Set.pi Set.univ fun _ : n ↦ D,
    Set.pi_mono fun _ _ ↦ hDC, MeasurableSet.univ_pi fun _ ↦ hD_meas, ?_, fun x ↦ ?_⟩
  · rw [volume_pi_pi]
    exact Finset.prod_eq_one fun _ _ ↦ hD_vol
  · refine ⟨fun i ↦ (h_uniq (x i)).choose, fun i _ ↦ (h_uniq (x i)).choose_spec.1, fun a ha ↦ ?_⟩
    exact funext fun i ↦ (h_uniq (x i)).choose_spec.2 _ (ha i trivial)

omit [SecondCountableTopology B] [LocallyCompactSpace B] [T2Space B]
  [(volume (α := B)).IsAddHaarMeasure] in
/-- A lattice map with a fundamental domain is injective. -/
lemma HasFundDomain.injective (h : HasFundDomain f C) : Function.Injective f := by
  obtain ⟨-, D, -, -, -, h_uniq⟩ := h
  intro a a' haa
  obtain ⟨c, hc, h_uni⟩ := h_uniq 0
  have h_eq := h_uni (c + (a - a')) (by
    change f (c + (a - a')) + 0 ∈ D
    rwa [map_add, map_sub, haa, sub_self, add_zero])
  exact sub_eq_zero.1 (add_eq_left.1 h_eq)

/-- Packing count: only finitely many lattice points lie in a compact set, since the corresponding
translates of the box are disjoint, of volume one, and lie in a compact set. -/
lemma HasFundDomain.finite_setOf_mem [BorelSpace B] (h : HasFundDomain f C) {K : Set B}
    (hK : IsCompact K) : {a : I | f a ∈ K}.Finite := by
  obtain ⟨hC, D, hDC, hD_meas, hD_vol, h_uniq⟩ := h
  let T (a : I) : Set B := (fun y ↦ -f a + y) ⁻¹' D
  have h_disj : Pairwise (Function.onFun Disjoint T) := fun a a' hne ↦
    Set.disjoint_left.2 fun y hy hy' ↦ hne <| neg_injective <|
      (h_uniq y).unique (show f (-a) + y ∈ D by rwa [map_neg])
        (show f (-a') + y ∈ D by rwa [map_neg])
  have h_sub (a : I) (ha : f a ∈ K) : T a ⊆ K + C := fun y hy ↦
    ⟨f a, ha, -f a + y, hDC hy, add_neg_cancel_left _ _⟩
  have h_vol (a : I) : volume (T a) = 1 := by
    rw [measure_preimage_add]
    exact hD_vol
  by_contra h_inf
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt ((hK.add hC).measure_lt_top (μ := volume)).ne
  obtain ⟨S, hS, h_card⟩ := Set.Infinite.exists_subset_card_eq h_inf N
  have h_le : (N : ENNReal) ≤ volume (K + C) :=
    calc (N : ENNReal) = ∑ a ∈ S, volume (T a) := by simp [h_vol, h_card]
      _ = volume (⋃ a ∈ S, T a) := (measure_biUnion_finset (h_disj.set_pairwise _)
          fun a _ ↦ measurable_const_add (-f a) hD_meas).symm
      _ ≤ volume (K + C) := measure_mono (Set.iUnion₂_subset fun a ha ↦ h_sub a (hS ha))
  exact (h_le.trans_lt hN).false

/-- A fundamental domain of volume one inside a compact set makes the image a lattice of covolume
one. -/
lemma HasFundDomain.isCovolOneLattice [BorelSpace B]
    (h : HasFundDomain f C) : IsCovolOneLattice f.range := by
  have h_disc : DiscreteTopology f.range := by
    obtain ⟨V, hV, hV0⟩ := exists_compact_mem_nhds (0 : B)
    have h_fin : (Subtype.val ⁻¹' V : Set f.range).Finite := by
      refine ((h.finite_setOf_mem hV).image fun a ↦ (⟨f a, a, rfl⟩ : f.range)).subset ?_
      rintro ⟨_, a, rfl⟩ ha
      exact ⟨a, ha, rfl⟩
    exact discreteTopology_of_isOpen_singleton_zero <| isOpen_singleton_of_finite_mem_nhds 0
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hV0)) h_fin
  obtain ⟨hC, D, hDC, hD_meas, hD_vol, h_uniq⟩ := h
  have h_cover (x : B) : ∃ γ ∈ f.range, γ + x ∈ C := by
    obtain ⟨a, ha, -⟩ := h_uniq x
    exact ⟨f a, ⟨a, rfl⟩, hDC ha⟩
  have h_cpt : CompactSpace (B ⧸ f.range) := by
    refine ⟨(hC.image (continuous_quotient_mk' (s := QuotientAddGroup.leftRel f.range))
      ).of_isClosed_subset isClosed_univ fun q _ ↦ ?_⟩
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      obtain ⟨γ, hγ, h_mem⟩ := h_cover x
      refine ⟨γ + x, h_mem, ?_⟩
      change ((γ + x : B) : B ⧸ f.range) = x
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff γ).2 hγ, zero_add]
  -- the quotient measure is the restriction to some domain, and all domains have the same volume
  have h_prob : IsProbabilityMeasure f.range.quotMeasure := by
    have : Countable f.range := countable_of_Lindelof_of_discrete
    obtain ⟨D', hD', h_one', h_eq⟩ := exists_addQuotMeasure_eq_restrict f.range (volume : Measure B)
    have h_one (x : B) : ∃! γ : f.range, γ +ᵥ x ∈ D := by
      obtain ⟨a, ha, h_uni⟩ := h_uniq x
      refine ⟨⟨f a, a, rfl⟩, ha, ?_⟩
      rintro ⟨_, a', rfl⟩ ha'
      exact Subtype.ext (congrArg f (h_uni a' ha'))
    refine ⟨?_⟩
    rw [h_eq, Measure.restrict_apply_univ, ← setLIntegral_one,
      setLIntegral_addTile_eq hD' h_one' hD_meas h_one measurable_const (fun _ _ ↦ rfl),
      setLIntegral_one, hD_vol]
  exact
    { toDiscreteTopology := h_disc, toCompactSpace := h_cpt,
      toIsProbabilityMeasure := h_prob, exists_compact_cover := ⟨C, hC, h_cover⟩ }

/-! ### The rational points of the adeles -/

open scoped Classical in
/-- A volume-preserving real-linear map from Minkowski space to `ℂ^places` carrying the Minkowski
embedding to `x ↦ (Φ v x)_v`: relabel the places and conjugate where `Φ v` requires it. -/
lemma exists_mixedEquiv :
    ∃ e : mixedEmbedding.mixedSpace E ≃ₗ[ℝ] (InfinitePlace E → ℂ),
      MeasurePreserving e ∧ ∀ x : E, e (mixedEmbedding E x) = fun v : InfinitePlace E ↦ Φ v x := by
  have h_no_real : IsEmpty {v : InfinitePlace E // v.IsReal} :=
    ⟨fun v ↦ not_isReal_iff_isComplex.2 (isComplex v.1) v.2⟩
  let ι : {v : InfinitePlace E // v.IsComplex} ≃ InfinitePlace E :=
    Equiv.subtypeUnivEquiv isComplex
  let σ (v : InfinitePlace E) : ℂ ≃ₗᵢ[ℝ] ℂ :=
    if v.embedding = Φ v then LinearIsometryEquiv.refl ℝ ℂ else Complex.conjLIE
  have h_σ (v : InfinitePlace E) (x : E) : σ v (v.embedding x) = Φ v x := by
    by_cases hv : v.embedding = Φ v
    · simp [σ, hv]
    · have h := Φ_mk_eq_or_star_eq v.embedding
      rw [mk_embedding] at h
      have h_conj := RingHom.congr_fun (h.resolve_left (Ne.symm hv)) x
      simp only [σ, if_neg hv, Complex.conjLIE_apply, ← h_conj]
      exact Complex.conj_conj _
  -- the map, its inverse being the same conjugations read backwards
  let e : mixedEmbedding.mixedSpace E ≃ₗ[ℝ] (InfinitePlace E → ℂ) :=
    (LinearEquiv.uniqueProd (R := ℝ)).trans <|
      (LinearEquiv.funCongrLeft ℝ ℂ ι.symm).trans <|
        LinearEquiv.piCongrRight fun v ↦ (σ v).toLinearEquiv
  have : IsProbabilityMeasure (volume : Measure ({v : InfinitePlace E // v.IsReal} → ℝ)) :=
    ⟨by rw [volume_pi, Measure.pi_univ]; simp⟩
  have h_snd : MeasurePreserving
      (Prod.snd : mixedEmbedding.mixedSpace E → ({v : InfinitePlace E // v.IsComplex} → ℂ)) :=
    measurePreserving_snd
  have h_relabel := volume_measurePreserving_piCongrLeft (fun _ : InfinitePlace E ↦ ℂ) ι
  have h_conj : MeasurePreserving fun (z : InfinitePlace E → ℂ) v ↦ σ v (z v) :=
    volume_preserving_pi fun v ↦ (σ v).measurePreserving
  have h_coe : ⇑e = (fun z v ↦ σ v (z v)) ∘
      MeasurableEquiv.piCongrLeft (fun _ : InfinitePlace E ↦ ℂ) ι ∘ Prod.snd := by
    funext p v
    have h := MeasurableEquiv.piCongrLeft_apply_apply ι
      (β := fun _ : InfinitePlace E ↦ ℂ) p.2 (ι.symm v)
    rw [ι.apply_symm_apply] at h
    exact congrArg (σ v) h.symm
  refine ⟨e, h_coe ▸ h_conj.comp (h_relabel.comp h_snd), fun x ↦ funext fun v ↦ h_σ v x⟩

open scoped Classical in
/-- For `φ : K → V` compatible with the Minkowski embedding, a closed ball times `Ô K` contains a
fundamental domain of volume one for `K` in `V × 𝔸f K`. -/
lemma exists_hasFundDomain {K V : Type*} [NormedRing V] [NormedSpace ℝ V] [ProperSpace V]
    [MeasureSpace V] [BorelSpace V] [Field K] [NumberField K] (φ : K →+* V)
    (e : mixedEmbedding.mixedSpace K ≃ₗ[ℝ] V) (he : MeasurePreserving e)
    (h_emb : ∀ a : K, e (mixedEmbedding K a) = φ a) :
    ∃ R > (0 : ℝ), HasFundDomain (φ.prod (algebraMap K (𝔸f K))).toAddMonoidHom
      (closedBall (0 : V) R ×ˢ Ô K) := by
  have h_integral (a : K) : algebraMap K (𝔸f K) a ∈ Ô K ↔
      a ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    change (a : 𝔸f K) ∈ Ô K ↔ _
    rw [algebraMap_mem_Ô, FractionalIdeal.mem_one_iff]
    exact IsIntegralClosure.isIntegral_iff (A := 𝓞 K)
  obtain ⟨F, h_meas, h_bounded, h_vol, h_unique⟩ :=
    exists_fundDomain_prod (φ.prod (algebraMap K (𝔸f K))).toAddMonoidHom (Ô K).toAddSubgroup 1
      h_integral exists_sub_mem_Ô e he h_emb
  obtain ⟨R, hR, h_ball⟩ := h_bounded.subset_closedBall_lt 0 0
  refine ⟨R, hR, (isCompact_closedBall 0 R).prod isCompact_Ô, F ×ˢ Ô K, Set.prod_mono_left h_ball,
    h_meas.prod isOpen_Ô.measurableSet, ?_, h_unique⟩
  -- `volume F · volÔ = 1`
  have h_one : (2⁻¹ ^ nrComplexPlaces K * ‖NumberField.discr K‖₊.sqrt) * volÔ K = 1 := by
    have h_sqrt : ‖NumberField.discr K‖₊.sqrt ≠ 0 :=
      NNReal.sqrt_eq_zero.not.2 (nnnorm_ne_zero_iff.2 (discr_ne_zero K))
    rw [volÔ, inv_pow]
    field_simp
  change volume (F ×ˢ (Ô K : Set (𝔸f K))) = 1
  rw [Measure.volume_eq_prod, Measure.prod_prod, h_vol, volume_Ô, Units.val_one,
    FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, ← ENNReal.coe_ofNat,
    ← ENNReal.coe_inv two_ne_zero, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
    h_one, ENNReal.coe_one]

open scoped Classical in
/-- The box for `E` in its adeles. -/
lemma exists_hasFundDomain_toAdele :
    ∃ R > (0 : ℝ), HasFundDomain (toAdele : E →+* 𝔸 E).toAddMonoidHom
      (closedBall (0 : InfinitePlace E → ℂ) R ×ˢ Ô E) := by
  obtain ⟨e, he, h_emb⟩ := exists_mixedEquiv (E := E)
  exact exists_hasFundDomain (RingHom.pi Φ : E →+* (InfinitePlace E → ℂ)) e he h_emb

instance isCovolOneLattice_ratAdeles : IsCovolOneLattice (ratAdeles E) := by
  obtain ⟨R, -, h_dom⟩ := exists_hasFundDomain_toAdele (E := E)
  exact h_dom.isCovolOneLattice

instance isCovolOneLattice_ratVectors : IsCovolOneLattice (ratVectors E n) := by
  obtain ⟨R, -, h_dom⟩ := exists_hasFundDomain_toAdele (E := E)
  exact (h_dom.pi (n := n)).isCovolOneLattice

instance isCovolOneLattice_ratMatrices [Fintype m] : IsCovolOneLattice (ratMatrices E m n) := by
  obtain ⟨R, -, h_dom⟩ := exists_hasFundDomain_toAdele (E := E)
  exact ((h_dom.pi (n := n)).pi (n := m)).isCovolOneLattice

/-- A compact set contains finitely many points of an injective discrete image. -/
lemma finite_preimage_of_discreteTopology_range {B I : Type*} [AddCommGroup B] [AddCommGroup I]
    [TopologicalSpace B] [IsTopologicalAddGroup B] [T2Space B] {f : I →+ B} {C : Set B}
    (hf_inj : Function.Injective f) (h_disc : DiscreteTopology f.range) (hC : IsCompact C) :
    (f ⁻¹' C).Finite := by
  have h_closed : IsClosed (f.range : Set B) := inferInstance
  have h_d : IsDiscrete (f.range : Set B) := isDiscrete_iff_discreteTopology.2 h_disc
  have h_fin : (C ∩ f.range).Finite :=
    (hC.inter_right h_closed).finite (h_d.mono Set.inter_subset_right)
  exact (h_fin.preimage hf_inj.injOn).subset fun a ha ↦ ⟨ha, a, rfl⟩

omit [SecondCountableTopology B] [LocallyCompactSpace B] [(volume (α := B)).IsAddHaarMeasure] in
lemma IsCovolOneLattice.finite_preimage (h : IsCovolOneLattice f.range)
    (hf_inj : Function.Injective f) (hC : IsCompact C) : (f ⁻¹' C).Finite :=
  finite_preimage_of_discreteTopology_range hf_inj h.toDiscreteTopology hC

lemma finite_setOf_toAdele_mem {K : Set (𝔸 E)} (hK : IsCompact K) :
    {x : E | toAdele x ∈ K}.Finite :=
  (isCovolOneLattice_ratAdeles (E := E)).finite_preimage (toAdele (E := E)).injective hK

lemma isCovolOneLattice_ratVectors.finite_preimage {K : Set (n → 𝔸 E)} (hK : IsCompact K) :
    {ξ : n → E | toAdele ∘ ξ ∈ K}.Finite :=
  IsCovolOneLattice.finite_preimage (isCovolOneLattice_ratVectors (E := E) (n := n))
    (toAdele (E := E)).injective.comp_left hK

lemma finite_setOf_map_toAdele_mem [Fintype m] {K : Set (Matrix m n (𝔸 E))} (hK : IsCompact K) :
    {A : Matrix m n E | A.map toAdele ∈ K}.Finite :=
  (isCovolOneLattice_ratMatrices (E := E) (m := m) (n := n)).finite_preimage
    (Matrix.map_injective (toAdele (E := E)).injective) hK

variable [StarAddMonoid B] [ContinuousStar B]

instance : IsClosed (X := B) (selfAdjoint B) := isClosed_eq continuous_star continuous_id

end New

end RationalLattice

end
