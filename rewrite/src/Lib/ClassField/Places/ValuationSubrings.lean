import Lib.Adelic.Adeles.Basic
import Lib.ClassField.Places.ProfiniteGalois
import Lib.General.Algebra.AdicCompletion
import Lib.General.Topology

/-!
# Primes of algebraic numbers, primes from p-adic embeddings, and `g · e f = n`

Model. A place `A` of `Ω` is divisibility by a prime. It lies over the prime `v` of `K` when an
integer of `K` is divisible by it exactly when it lies in `v`. A root of a monic equation whose
coefficients are integral is integral. Inertia moves an integer by a multiple of the prime, so it
is trivial on a finite set of numbers at all primes not dividing the differences of their
conjugates. An embedding into a `p`-adic field defines the prime `‖σ x‖ < 1`, and extends to the
completion by limits of congruences.
-/

noncomputable section

section Places

open New NumberField IsDedekindDomain.HeightOneSpectrum Pointwise Ideal Cohomology WithZero
  Valuation IsScalarTower RingOfIntegers IsLocalRing Algebra IsGaloisGroup
open scoped Polynomial
variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}

namespace New.Cohomology

/-! ### Integrality and the centre -/

/-- A root of a monic polynomial with integral coefficients is integral: otherwise the leading term
is larger than all the others together. -/
lemma valuation_le_one_of_monic {R F Γ₀ : Type*} [CommRing R] [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (f : R →+* F) (p : R[X])
    (hp : p.Monic) (h_coeff : ∀ i, v (f (p.coeff i)) ≤ 1) (x : F) (hx : p.eval₂ f x = 0) :
    v x ≤ 1 := by
  by_contra h
  have h_one : 1 < v x := not_le.mp h
  have h_pos : 0 < v x := zero_lt_one.trans h_one
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at hx
  have h_small : v (∑ i ∈ Finset.range p.natDegree, f (p.coeff i) * x ^ i) <
      v (x ^ p.natDegree) := by
    refine v.map_sum_lt ?_ fun i hi ↦ ?_
    · rw [map_pow]
      exact (pow_pos h_pos _).ne'
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left zero_le' (h_coeff i)).trans_lt
        (pow_lt_pow_right₀ h_one (Finset.mem_range.mp hi))
  rw [eq_neg_of_add_eq_zero_left hx, Valuation.map_neg] at h_small
  exact lt_irrefl _ h_small

/-- Algebraic integers are integral for every valuation. -/
lemma valuation_le_one_of_isIntegral_int {F Γ₀ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {x : F} (hx : IsIntegral ℤ x) :
    v x ≤ 1 := by
  obtain ⟨p, hp, h0⟩ := hx
  exact valuation_le_one_of_monic v (algebraMap ℤ F) p hp
    (fun i ↦ by rw [eq_intCast]; exact v.integer.intCast_mem _) x h0

variable (A) in
theorem algebraMap_ringOfIntegers_mem (x : 𝓞 K) : algebraMap K Ω x ∈ A :=
  (A.valuation_le_one_iff _).mp <| valuation_le_one_of_isIntegral_int _
    (x.2.map (algebraMap K Ω).toIntAlgHom)

/-- The integers of `K` divisible by the prime of `A`. -/
def centrePrime (K : Type*) [Field K] [Algebra K Ω] (A : ValuationSubring Ω) : Ideal (𝓞 K) where
  carrier := {x | A.valuation (algebraMap K Ω x) < 1}
  zero_mem' := by
    show A.valuation (algebraMap K Ω ((0 : 𝓞 K) : K)) < 1
    rw [map_zero, map_zero, map_zero]
    exact zero_lt_one
  add_mem' {a b} ha hb := by
    show A.valuation (algebraMap K Ω ((a + b : 𝓞 K) : K)) < 1
    rw [map_add, map_add]
    exact A.valuation.map_add_lt ha hb
  smul_mem' c x hx := by
    show A.valuation (algebraMap K Ω ((c * x : 𝓞 K) : K)) < 1
    rw [map_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le'
      ((A.valuation_le_one_iff _).mpr (algebraMap_ringOfIntegers_mem A c))).trans_lt hx

lemma mem_centrePrime {x : 𝓞 K} : x ∈ centrePrime K A ↔ valuationVia K A x < 1 := Iff.rfl

/-- In a tower the valuation of `A` on `k` extends the one on `K`. -/
instance {k : Type*} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] :
    (A.valuation.comap <| algebraMap K _).HasExtension (A.valuation.comap (algebraMap k Ω)) := by
  refine ⟨?_⟩
  rw [algebraMap_eq K k Ω]
  exact Valuation.IsEquiv.refl

private lemma lt_one_iff_le_exp (t : ℤᵐ⁰) : t < 1 ↔ t ≤ exp (-1) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [← exp_log ht, ← exp_zero, exp_lt_exp, exp_le_exp]
  omega

/-- If `A` induces `w` on `K`, its uniformisers are the `π` with `w π = exp (-1)`. -/
theorem isUniformiser_iff_of_isEquiv (h_equiv : (A.valuation.comap (algebraMap K Ω)).IsEquiv w)
    (h_exists : ∃ p : K, w p = exp (-1)) {π : K} :
    IsUniformiser A π ↔ w π = exp (-1) := by
  have h_iff : IsUniformiser A π ↔ ∀ x : K, w x ≤ exp (-1) ↔ w x ≤ w π := by
    refine forall_congr' fun x ↦ iff_congr ?_ (h_equiv x π)
    exact h_equiv.lt_one_iff_lt_one.trans (lt_one_iff_le_exp _)
  rw [h_iff]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h_exists
    exact le_antisymm ((h π).mpr le_rfl) (hp ▸ (h p).mp hp.le)
  · intro h x
    rw [h]

end Cohomology

instance : (centrePrime K A).IsPrime := by
  have h_le (a : 𝓞 K) : A.valuation (algebraMap K Ω a) ≤ 1 :=
    (A.valuation_le_one_iff _).mpr (algebraMap_ringOfIntegers_mem A a)
  refine ⟨(ne_top_iff_one _).mpr fun h ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : A.valuation (algebraMap K Ω ((1 : 𝓞 K) : K)) < 1 := h
    rw [map_one, map_one, map_one] at h1
    exact lt_irrefl _ h1
  · by_contra h
    rw [not_or] at h
    have ha : A.valuation (algebraMap K Ω a) = 1 := le_antisymm (h_le a) (not_lt.mp h.1)
    have hb : A.valuation (algebraMap K Ω b) = 1 := le_antisymm (h_le b) (not_lt.mp h.2)
    have h1 : A.valuation (algebraMap K Ω ((a * b : 𝓞 K) : K)) < 1 := hab
    rw [map_mul, map_mul, map_mul, ha, hb, one_mul] at h1
    exact lt_irrefl _ h1

variable {v v' : FinPlace K} (h : IsPlaceOver A v)
  {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

namespace IsPlaceOver

/-! ### Properties of a place over a prime -/

theorem of_le_centrePrime [NumberField K]
    (h_le : v.asIdeal ≤ centrePrime K A) : IsPlaceOver A v := by
  have h_eq : v.asIdeal = centrePrime K A :=
    v.isMaximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance) h_le
  intro x
  rw [h_eq]
  rfl

lemma isPlaceOver_below {u : FinPlace L} (hu : IsPlaceOver A u) : IsPlaceOver A (u.below K) :=
  fun x ↦ by simpa [IsScalarTower.algebraMap_apply K L Ω] using hu (mapRingHom (algebraMap K L) x)

lemma centrePrime_liesOver (h : IsPlaceOver A v) : (centrePrime Ω A).LiesOver v.asIdeal :=
  ⟨Ideal.ext fun x ↦ (h x).symm⟩

/-- The valuation of `A` on `K` is the `v`-adic one: write a `v`-integral number as `a / s` with
`s ∉ v`, and otherwise write its inverse as `a / s` with `a ∈ v`. -/
lemma isEquiv [NumberField K] (h : IsPlaceOver A v) :
    (A.valuation.comap (algebraMap K Ω)).IsEquiv (v.valuation K) := by
  have h_int (a : 𝓞 K) : A.valuation (algebraMap K Ω a) ≤ 1 :=
    (A.valuation_le_one_iff _).mpr (algebraMap_ringOfIntegers_mem A a)
  have h_unit (s : 𝓞 K) (hs : s ∉ v.asIdeal) : A.valuation (algebraMap K Ω s) = 1 :=
    le_antisymm (h_int s) (not_lt.mp fun hlt ↦ hs ((h s).mp hlt))
  have h_frac (x : K) (hx : v.valuation K x ≤ 1) :
      ∃ a s : 𝓞 K, s ∉ v.asIdeal ∧ x = (a : K) * (s : K)⁻¹ := by
    have h_mem : x ∈ v.valuationSubringAtPrime K := by
      rw [v.valuationSubringAtPrime_eq_valuationSubring]
      exact hx
    obtain ⟨a, s, hs, h_eq⟩ := h_mem
    exact ⟨a, s, hs, h_eq⟩
  have h_pos (x : K) (hx : v.valuation K x ≤ 1) : A.valuation (algebraMap K Ω x) ≤ 1 := by
    obtain ⟨a, s, hs, rfl⟩ := h_frac x hx
    rw [map_mul, map_inv₀, map_mul, map_inv₀, h_unit s hs, inv_one, mul_one]
    exact h_int a
  have h_neg (x : K) (hx : 1 < v.valuation K x) : 1 < A.valuation (algebraMap K Ω x) := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact not_lt_zero' hx
    have hx_inv : v.valuation K x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hx
    obtain ⟨a, s, hs, h_eq⟩ := h_frac x⁻¹ hx_inv.le
    have hsv : v.valuation K (s : K) = 1 := (v.valuation_eq_one_iff_notMem (K := K)).mpr hs
    have hav : v.valuation K (a : K) < 1 := by
      rw [h_eq, map_mul, map_inv₀, hsv, inv_one, mul_one] at hx_inv
      exact hx_inv
    have haA : A.valuation (algebraMap K Ω a) < 1 :=
      (h a).mpr ((v.valuation_lt_one_iff_mem (K := K) a).mp hav)
    have hA_inv : A.valuation (algebraMap K Ω x⁻¹) < 1 := by
      rw [h_eq, map_mul, map_inv₀, map_mul, map_inv₀, h_unit s hs, inv_one, mul_one]
      exact haA
    have h_ne : algebraMap K Ω x ≠ 0 := (_root_.map_ne_zero _).mpr hx0
    rw [map_inv₀, map_inv₀] at hA_inv
    exact (inv_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_ne))).mp hA_inv
  refine Valuation.isEquiv_of_val_le_one fun {x} ↦ ⟨fun hx ↦ ?_, h_pos x⟩
  exact not_lt.mp fun h1 ↦ (h_neg x h1).not_ge hx

lemma valuationVia_eq_one_iff [NumberField K] (h : IsPlaceOver A v) {x : K} :
    valuationVia K A x = 1 ↔ v.valuation K x = 1 :=
  h.isEquiv.eq_one_iff_eq_one

lemma unique (h : IsPlaceOver A v) (h' : IsPlaceOver A v') : v = v' :=
  HeightOneSpectrum.ext (Ideal.ext fun x ↦ (h x).symm.trans (h' x))

lemma valuation_natCast_lt_one_iff (h : IsPlaceOver A v) {n : ℕ} : A n < 1 ↔ ↑n ∈ v.asIdeal := by
  have h_n := h (n : 𝓞 K)
  simpa using h_n

lemma valuation_natCast_eq_one_iff (h : IsPlaceOver A v) {n : ℕ} : A n = 1 ↔ ↑n ∉ v.asIdeal := by
  have h_le : A.valuation (n : Ω) ≤ 1 := (A.valuation_le_one_iff _).mpr (natCast_mem A n)
  rw [← h.valuation_natCast_lt_one_iff, not_lt]
  exact ⟨fun h1 ↦ h1.ge, fun h1 ↦ le_antisymm h_le h1⟩

lemma valuation_q_lt_one [NumberField K] (h : IsPlaceOver A v) : A v.q < 1 :=
  h.valuation_natCast_lt_one_iff.mpr (absNorm_mem _)

lemma isUniformiser_iff [NumberField K] (h : IsPlaceOver A v) {π : K} :
    IsUniformiser A π ↔ v.valuation K π = exp (-1) :=
  isUniformiser_iff_of_isEquiv h.isEquiv (v.valuation_exists_uniformizer K)

lemma smul (h : IsPlaceOver A v) [SMulCommClass Γ K Ω] (g : Γ) : IsPlaceOver (g • A) v := by
  intro x
  have h_move := smul_apply_smul_lt_one_iff (A := A) g (x := algebraMap K Ω x)
  rw [smul_algebraMap] at h_move
  exact h_move.trans (h x)

end IsPlaceOver

/-- The chosen place over `v` lies over `v`: a valuation ring dominating the local ring of `v`
exists by Chevalley's theorem. -/
lemma FinPlace.isPlaceOver_placeOver [NumberField K] [Algebra K New.Ω] (v : FinPlace K) :
    IsPlaceOver (placeOver v) v := by
  refine isPlaceOver_placeOver_of_exists v ?_
  obtain ⟨B, hB, h_loc⟩ :=
    exists_factor_valuationRing (algebraMap (v.valuationSubringAtPrime K) New.Ω)
  refine ⟨B, .of_le_centrePrime fun x hx ↦ ?_⟩
  have h_max : algebraMap (𝓞 K) (v.valuationSubringAtPrime K) x ∈ maximalIdeal _ :=
    (over_def (maximalIdeal _) v.asIdeal).le hx
  have h_non : (⟨_, hB (algebraMap (𝓞 K) (v.valuationSubringAtPrime K) x)⟩ : B) ∈
      maximalIdeal B := fun hu ↦ h_max (h_loc.map_nonunit _ hu)
  exact (B.valuation_lt_one_iff _).mp h_non

/-- The prime `(p)` of the integers of `ℚ`. -/
def ratPlace {p : ℕ} (hp : p.Prime) : FinPlace ℚ :=
  have h_prime : _root_.Prime (p : 𝓞 ℚ) :=
    (MulEquiv.prime_iff Rat.ringOfIntegersEquiv.toMulEquiv).mp (by
      change _root_.Prime (Rat.ringOfIntegersEquiv (p : 𝓞 ℚ))
      rw [map_natCast]
      exact Nat.prime_iff_prime_int.mp hp)
  { asIdeal := span {(p : 𝓞 ℚ)}
    isPrime := (span_singleton_prime h_prime.ne_zero).mpr h_prime
    ne_bot := by simpa [span_singleton_eq_bot] using h_prime.ne_zero }

lemma q_ratPlace {p : ℕ} (hp : p.Prime) : (ratPlace hp).q = p := by
  change absNorm (span {(p : 𝓞 ℚ)}) = p
  rw [absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)), Algebra.norm_algebraMap,
    RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast]

lemma valuation_eq_one_of_ne_ratPlace {p : ℕ} (hp : p.Prime) {w : FinPlace ℚ}
    (hw : w ≠ ratPlace hp) : w.valuation ℚ p = 1 := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), w.valuation_eq_one_iff_notMem (K := ℚ)]
  intro h_mem
  have h_le : (ratPlace hp).asIdeal ≤ w.asIdeal := (span_singleton_le_iff_mem _).mpr h_mem
  exact hw (HeightOneSpectrum.ext
    ((ratPlace hp).isMaximal.eq_of_le w.isPrime.ne_top h_le).symm)

lemma valuation_ratPlace {p : ℕ} (hp : p.Prime) : (ratPlace hp).valuation ℚ p = exp (-1) := by
  rw [← map_natCast (algebraMap (𝓞 ℚ) ℚ), (ratPlace hp).valuation_of_algebraMap]
  exact (ratPlace hp).intValuation_singleton (Nat.cast_ne_zero.mpr hp.ne_zero) rfl

lemma isPlaceOver_ratPlace_of_valuation_lt_one {p : ℕ} (hp : p.Prime) {A : ClosurePlace}
    (hA : A.valuation p < 1) : IsPlaceOver A (ratPlace hp) := by
  refine .of_le_centrePrime ((span_singleton_le_iff_mem _).mpr ?_)
  change A.valuation (algebraMap ℚ New.Ω ((p : 𝓞 ℚ) : ℚ)) < 1
  rwa [map_natCast, map_natCast]

lemma exists_rat_place_of_prime {p : ℕ} (hp : p.Prime) :
    ∃ v : FinPlace ℚ,
      -- (a)
      (v.q = p ∧ ∀ w : FinPlace ℚ, w ≠ v → w.valuation ℚ p = 1) ∧
      -- (b)
      v.valuation ℚ p = exp (-1) ∧
      -- (c)
      ∀ A : ClosurePlace, A.valuation p < 1 → IsPlaceOver A v :=
  ⟨ratPlace hp, ⟨q_ratPlace hp, fun _ hw ↦ valuation_eq_one_of_ne_ratPlace hp hw⟩,
    valuation_ratPlace hp, fun _ hA ↦ isPlaceOver_ratPlace_of_valuation_lt_one hp hA⟩

variable [NumberField K] [NumberField L]

variable (K) [TopologicalSpace Γ] [G : IsProGalois Γ K Ω] [Algebra.IsAlgebraic K Ω]

instance : Algebra.IsAlgebraic (𝓞 K) Ω :=
  IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic K Ω)

instance : IsGaloisGroup Γ (𝓞 K) (𝓞 Ω) := by
  have h_frac : IsFractionRing (𝓞 Ω) Ω :=
    IsIntegralClosure.isFractionRing_of_algebraic (𝓞 K) (𝓞 Ω) (by simp)
  exact G.of_isFractionRing ..

/-- A valuation that is not trivial on some `x ≠ 0` divides a prime of `K`: if all non-zero
integers of `K` were units, `x` and `x⁻¹` would both be integral over units. -/
lemma exists_isPlaceOver_of_val_ne_one {x : Ω} (hx : x ≠ 0) (hx_val : A x ≠ 1) :
    ∃ v : FinPlace K, IsPlaceOver A v := by
  refine ⟨{ asIdeal := centrePrime K A, isPrime := inferInstance, ne_bot := fun h_bot ↦ ?_ },
    .of_le_centrePrime le_rfl⟩
  have h_unit (b : 𝓞 K) (hb : b ≠ 0) : A.valuation (algebraMap K Ω b) = 1 :=
    le_antisymm ((A.valuation_le_one_iff _).mpr (algebraMap_ringOfIntegers_mem A b))
      (not_lt.mp fun hlt ↦ hb ((Submodule.eq_bot_iff _).mp h_bot b hlt))
  have h_base (c : K) : A.valuation (algebraMap K Ω c) ≤ 1 := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) c
    rw [map_div₀, map_div₀]
    change A.valuation (algebraMap K Ω (a : K)) / A.valuation (algebraMap K Ω (b : K)) ≤ 1
    rw [h_unit b (nonZeroDivisors.ne_zero hb), div_one]
    exact (A.valuation_le_one_iff _).mpr (algebraMap_ringOfIntegers_mem A a)
  have h_le (y : Ω) : A.valuation y ≤ 1 :=
    have h_int : IsIntegral K y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    valuation_le_one_of_monic _ (algebraMap K Ω) (minpoly K y) (minpoly.monic h_int)
      (fun i ↦ h_base _) y (minpoly.aeval K y)
  have h_inv := h_le x⁻¹
  rw [map_inv₀] at h_inv
  have h_pos : 0 < A.valuation x := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  exact hx_val (le_antisymm (h_le x) ((inv_le_one₀ h_pos).mp h_inv))

variable {K}

/-! ### The action of the Galois group on places -/

/-- Only finitely many primes have inertia outside a given open subgroup: such inertia moves one
of finitely many integers to another conjugate, so the prime divides one of finitely many non-zero
differences. -/
lemma finite_ramified {U : Subgroup Γ} (hU : U.IsOpen) :
    ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ∀ A : ValuationSubring Ω, IsPlaceOver (K := K) A v → inertiaGroup Γ A ≤ U := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_smul_eq_subset (Ω := Ω) (K := K) hU U.one_mem
  have h_mult (x : Ω) : ∃ m : 𝓞 K, m ≠ 0 ∧ IsIntegral (𝓞 K) (m • x) :=
    (Algebra.IsAlgebraic.isAlgebraic x).exists_integral_multiple
  choose m hm0 hm using h_mult
  let y (x : Ω) : Ω := m x • x
  have h_orbit (x : Ω) : (MulAction.orbit Γ (y x)).Finite := by
    have : Finite (Γ ⧸ MulAction.stabilizer Γ (y x)) :=
      Subgroup.quotient_finite_of_isOpen _ (G.isOpen_stabilizer (y x))
    exact Set.finite_coe_iff.mp
      (Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer Γ (y x)).symm)
  let D : Set Ω := ⋃ x ∈ S, (fun z ↦ z - y x) '' (MulAction.orbit Γ (y x) \ {y x})
  have hD : D.Finite := S.finite_toSet.biUnion fun x _ ↦ ((h_orbit x).diff).image _
  -- each difference is divisible only by finitely many primes
  have h_bad (d : Ω) (hd : d ∈ D) : ∀ᶠ v : FinPlace K in Filter.cofinite,
      ∀ A : ValuationSubring Ω, IsPlaceOver (K := K) A v → ¬ A.valuation d < 1 := by
    obtain ⟨x, -, z, ⟨⟨g, rfl⟩, h_ne⟩, rfl⟩ := Set.mem_iUnion₂.mp hd
    have hy : IsIntegral ℤ (y x) := isIntegral_trans (R := ℤ) (A := 𝓞 K) _ (hm x)
    have hd_int : IsIntegral ℤ (g • y x - y x) :=
      (hy.map (toRingHom Γ Ω g).toIntAlgHom).sub hy
    let d' : 𝓞 Ω := ⟨g • y x - y x, hd_int⟩
    have hd' : d' ≠ 0 := fun h0 ↦
      h_ne (sub_eq_zero.mp (congrArg (fun z : 𝓞 Ω ↦ (z : Ω)) h0))
    have hI : (span {d'}).under (𝓞 K) ≠ ⊥ := under_ne_bot _ (span_singleton_eq_bot.not.mpr hd')
    obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hI
    refine (finite_factors (I := span {c}) (by simpa [span_singleton_eq_bot] using hc0))
      |>.eventually_cofinite_notMem.mono fun v hv A hA h_small ↦ hv ?_
    refine dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr ((hA c).mp ?_))
    obtain ⟨e, he⟩ := mem_span_singleton'.mp (show algebraMap (𝓞 K) (𝓞 Ω) c ∈ span {d'} from hc)
    have h_eq : algebraMap K Ω c = (e : Ω) * (d' : Ω) :=
      (congrArg (fun z : 𝓞 Ω ↦ (z : Ω)) he).symm
    rw [h_eq, map_mul]
    exact (mul_le_of_le_one_left zero_le'
      (valuation_le_one_of_isIntegral_int _ e.2)).trans_lt h_small
  filter_upwards [hD.eventually_all.mpr h_bad] with v hv A hA σ hσ
  refine hS σ fun x hx ↦ ?_
  rw [one_smul]
  have hy : IsIntegral ℤ (y x) := isIntegral_trans (R := ℤ) (A := 𝓞 K) _ (hm x)
  have h_fix : σ • y x = y x := by
    by_contra h_ne
    refine hv (σ • y x - y x) (Set.mem_iUnion₂.mpr ⟨x, hx, σ • y x,
      ⟨MulAction.mem_orbit _ σ, h_ne⟩, rfl⟩) A hA ?_
    have h_cong := hσ.2 (y x) (valuation_le_one_of_isIntegral_int _ hy)
    rwa [pow_one] at h_cong
  have h_smul (z : Ω) : y z = algebraMap K Ω (m z) * z := by
    simp only [y, Algebra.smul_def]
    rfl
  rw [h_smul, smul_mul', smul_algebraMap] at h_fix
  refine mul_left_cancel₀ ?_ h_fix
  exact (_root_.map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (hm0 x))

variable (Γ)

include h

omit [Algebra.IsAlgebraic K Ω] in
lemma IsPlaceOver.exists_above [Algebra.IsAlgebraic L Ω] :
    ∃ u : FinPlace L, IsPlaceOver A u ∧ u.below K = v := by
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp v.ne_bot
  have h_ne : algebraMap K Ω c ≠ 0 :=
    (_root_.map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hc0)
  obtain ⟨u, hu⟩ : ∃ u : FinPlace L, IsPlaceOver A u :=
    exists_isPlaceOver_of_val_ne_one L h_ne ((h c).mpr hc).ne
  exact ⟨u, hu, hu.isPlaceOver_below.unique h⟩

/-- `Γ` is transitive on the places over `v`. -/
lemma IsPlaceOver.exists_smul (hA' : IsPlaceOver A' v) : ∃ g : Γ, g • A = A' := by
  let _ : TopologicalSpace (𝓞 Ω) := ⊥
  have : DiscreteTopology (𝓞 Ω) := ⟨rfl⟩
  have h_cont : ContinuousSMul Γ (𝓞 Ω) := continuousSMul_iff_stabilizer_isOpen.mpr fun x ↦
    Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Γ (x : Ω))
      (fun σ hσ ↦ RingOfIntegers.ext hσ) (G.isOpen_stabilizer (x : Ω))
  obtain ⟨g, hg⟩ : ∃ g : Γ, centrePrime Ω A' = g • centrePrime Ω A :=
    IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 K) _ _
      (h.centrePrime_liesOver.over.symm.trans hA'.centrePrime_liesOver.over)
  refine ⟨g, SetLike.ext fun x ↦ ?_⟩
  -- compare the two places on the number field `K(x)`
  have : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have : NumberField (IntermediateField.adjoin K {x}) := .of_module_finite K _
  obtain ⟨w, hw, -⟩ : ∃ w : FinPlace (IntermediateField.adjoin K {x}),
      IsPlaceOver A' w ∧ w.below K = v := hA'.exists_above
  have hw_g : IsPlaceOver (g • A) w := fun z ↦ by
    set z' : 𝓞 Ω := algebraMap (𝓞 (IntermediateField.adjoin K {x})) (𝓞 Ω) z with hz'
    have h_centre : z' ∈ g • centrePrime Ω A ↔ z' ∈ centrePrime Ω A' := by rw [hg]
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h_centre
    have h_move := smul_apply_smul_lt_one_iff (A := A) g (x := g⁻¹ • (z' : Ω))
    rw [smul_inv_smul] at h_move
    exact h_move.trans (h_centre.trans (hw z))
  have h_equiv := hw_g.isEquiv.trans hw.isEquiv.symm
  have h_x := h_equiv.le_one_iff_le_one
    (x := (⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ : IntermediateField.adjoin K {x}))
  exact (ValuationSubring.valuation_le_one_iff _ _).symm.trans
    (h_x.trans (ValuationSubring.valuation_le_one_iff _ _))

end New

end Places

/-!
## The prime of a p-adic embedding and the extension to finite adeles
-/

section PadicEmbedding

open NumberField Valued NormedField Valuation ComplexConjugate IntermediateField Module
  IsDenseInducing NNReal New.Cohomology WithZero

namespace New

variable {E : Type*} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
  {F : Type*} [NormedField F] [IsUltrametricDist F] [CharZero F] [PadicField F p] (σ : E →+* F)

omit [Fact p.Prime] [CharZero F] [PadicField F p] in
lemma norm_le_one_of_isIntegral {R : Type*} [CommRing R] (ι : R →+* F) {x : R}
    (hx : IsIntegral ℤ x) : ‖ι x‖ ≤ 1 := by
  have h := valuation_le_one_of_isIntegral_int (NormedField.valuation (K := F))
    (hx.map ι.toIntAlgHom)
  exact_mod_cast h

omit [NumberField E] [CharZero F] in
lemma norm_ringOfIntegers_le (x : 𝓞 E) : ‖σ x‖ ≤ 1 := norm_le_one_of_isIntegral σ x.prop

/-! ### The prime induced by an embedding -/

private lemma mem_centrePrime_comap (x : 𝓞 E) :
    x ∈ Cohomology.centrePrime E (valuation.comap σ).valuationSubring ↔ ‖σ x‖ < 1 := by
  have h := (isEquiv_valuation_valuationSubring (valuation.comap σ)).lt_one_iff_lt_one
    (x := (x : E))
  exact h.symm.trans (by exact_mod_cast Iff.rfl)

/-- The prime `{x ∈ 𝓞 E : ‖σ x‖ < 1}`. -/
def placeOfEmb : FinPlace E where
  asIdeal := Cohomology.centrePrime E (valuation.comap σ).valuationSubring
  isPrime := inferInstance
  ne_bot h_bot := by
    have h_mem : (p : 𝓞 E) ∈ Cohomology.centrePrime E (valuation.comap σ).valuationSubring := by
      rw [mem_centrePrime_comap]
      simpa using norm_p_lt_one (p := p) (F := F)
    rw [h_bot, Submodule.mem_bot] at h_mem
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h_mem)

omit [CharZero F] in
lemma isEquiv_placeOfEmb : (valuation.comap σ).IsEquiv ((placeOfEmb σ).valuation E) :=
  (isEquiv_valuation_valuationSubring _).trans (IsPlaceOver.of_le_centrePrime le_rfl).isEquiv

omit [CharZero F] in
@[simp]
lemma mem_placeOfEmb (x : 𝓞 E) : x ∈ (placeOfEmb σ).asIdeal ↔ ‖σ x‖ < 1 :=
  mem_centrePrime_comap σ x

attribute [irreducible] placeOfEmb

/-- `ℂ → ℂ_p` through an isomorphism of `ℂ` with the algebraic closure of `ℚ_p`. -/
abbrev complexToCp (ι : ℂ ≃+* PadicAlgCl p) : ℂ →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).comp ι.toRingHom

/-- The prime of `E` induced by `ιℓ ∘ σ`. -/
abbrev inducedPrime [PadicIso p] (σ : E →+* ℂ) : FinPlace E := placeOfEmb (ιℓ.toRingHom.comp σ)

omit [CharZero F] in
@[simp high]
lemma natCast_mem_placeOfEmb : (p : 𝓞 E) ∈ (placeOfEmb σ).asIdeal := by
  rw [mem_placeOfEmb]
  simpa using norm_p_lt_one (p := p) (F := F)

/-- `ℚ_p(σ E)` is finite over `ℚ_p`: the images of a `ℚ`-basis of `E` generate it. -/
instance : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range σ)) := by
  let b := Module.finBasis ℚ E
  have h_eq : adjoin ℚ_[p] (Set.range σ) = adjoin ℚ_[p] (Set.range fun i ↦ σ (b i)) := by
    refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin.mono _ _ _ ?_)
    · rintro _ ⟨x, rfl⟩
      rw [← b.sum_repr x, map_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [map_rat_smul σ, Rat.smul_def]
      exact mul_mem (ratCast_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨b i, rfl⟩
  rw [h_eq]
  have : Finite (Set.range fun i ↦ σ (b i)) := (Set.finite_range _).to_subtype
  refine finiteDimensional_adjoin ?_
  rintro _ ⟨i, rfl⟩
  exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map σ.toRatAlgHom).tower_top

/-! ### Extension to the completion and to finite adeles -/

/-- `σ` extends continuously to the completion at `placeOfEmb σ`, with values in `ℚ_p(σ E)`:
`x ∈ 𝔭 ^ n` makes `σ x` small, so limits exist; integrality passes to limits, which gives the
comparison of valuations. -/
lemma exists_placeOfEmb_extension :
    ∃ φ : LocField (placeOfEmb σ) →+* F,
      Continuous φ ∧
      (∀ x : E, φ (algebraMap E (LocField (placeOfEmb σ)) x) = σ x) ∧
      (∀ x : LocField (placeOfEmb σ), φ x ∈ adjoin ℚ_[p] (Set.range σ)) ∧
      (valuation.comap φ).IsEquiv Valued.v := by
  set L : IntermediateField ℚ_[p] F := adjoin ℚ_[p] (Set.range σ) with hL
  have : CompleteSpace L := FiniteDimensional.complete ℚ_[p] L
  let σL : E →+* L := σ.codRestrict L fun x ↦ subset_adjoin _ _ ⟨x, rfl⟩
  have h_eqv := isEquiv_placeOfEmb (p := p) σ
  have h_le (a b : E) : (placeOfEmb σ).valuation E a ≤ (placeOfEmb σ).valuation E b ↔
      ‖σ a‖ ≤ ‖σ b‖ := by
    refine (h_eqv a b).symm.trans ?_
    exact_mod_cast Iff.rfl
  obtain ⟨π, hπ⟩ := (placeOfEmb σ).valuation_exists_uniformizer E
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have hσπ : ‖σ π‖ < 1 := by
    have h_lt : (placeOfEmb σ).valuation E π < (placeOfEmb σ).valuation E 1 := by
      rw [map_one, hπ, ← exp_zero, exp_lt_exp]
      omega
    have h := lt_of_not_ge fun hc ↦ h_lt.not_ge ((h_le 1 π).mpr hc)
    rwa [map_one, norm_one] at h
  let seminormed_E : SeminormedRing E :=
    SeminormedRing.induced E (LocField (placeOfEmb σ)) (FinitePlace.embedding (placeOfEmb σ))
  have h_inducing : IsUniformInducing (algebraMap E (LocField (placeOfEmb σ))) := ⟨rfl⟩
  have h_dense : DenseRange (algebraMap E (LocField (placeOfEmb σ))) :=
    (placeOfEmb σ).denseRange_algebraMap E
  have h_unif : UniformContinuous σL := by
    refine uniformContinuous_of_tendsto_zero (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hσπ
    set y : LocField (placeOfEmb σ) := algebraMap E (LocField (placeOfEmb σ)) (π ^ n) with hy
    have hy0 : Valued.v y ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr (pow_ne_zero n hπ0))
    have h_nhds : {z : LocField (placeOfEmb σ) | Valued.v z < Valued.v y} ∈ nhds 0 :=
      (isOpen_v_lt (placeOfEmb σ) _).mem_nhds (by
        show Valued.v (0 : LocField (placeOfEmb σ)) < Valued.v y
        rw [map_zero]
        exact zero_lt_iff.mpr hy0)
    have h_pre : algebraMap E (LocField (placeOfEmb σ)) ⁻¹'
        {z | Valued.v z < Valued.v y} ∈ nhds (0 : E) := by
      rw [h_inducing.isInducing.nhds_eq_comap, map_zero]
      exact Filter.preimage_mem_comap h_nhds
    filter_upwards [h_pre] with x hx
    have hx' : (placeOfEmb σ).valuation E x ≤ (placeOfEmb σ).valuation E (π ^ n) := by
      have h := le_of_lt (show Valued.v (algebraMap E (LocField (placeOfEmb σ)) x) < Valued.v y
        from hx)
      rwa [hy, v_algebraMap_eq_valuation, v_algebraMap_eq_valuation] at h
    have h_norm := (h_le x (π ^ n)).mp hx'
    rw [map_pow, norm_pow] at h_norm
    rw [dist_zero_right]
    exact h_norm.trans_lt hn
  let φ : LocField (placeOfEmb σ) →+* L := extendRingHom h_inducing h_dense h_unif
  have hφ_cont : Continuous φ :=
    (uniformContinuous_uniformly_extend h_inducing h_dense h_unif).continuous
  have hφ_ext (x : E) : (φ (algebraMap E (LocField (placeOfEmb σ)) x) : F) = σ x := by
    simp [φ, σL, extendRingHom, extend_eq, h_unif.continuous]
  let ψ : LocField (placeOfEmb σ) →+* F := (algebraMap L F).comp φ
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp hφ_cont
  -- integral elements of the completion are limits of integral elements of `E`
  have h_int (u : LocField (placeOfEmb σ)) (hu : Valued.v u ≤ 1) : ‖ψ u‖ ≤ 1 := by
    have h_open : IsOpen {z : LocField (placeOfEmb σ) | Valued.v z ≤ 1} :=
      Valued.isOpen_integer (LocField (placeOfEmb σ))
    have h_sub : closure ({z : LocField (placeOfEmb σ) | Valued.v z ≤ 1} ∩
        Set.range (algebraMap E (LocField (placeOfEmb σ)))) ⊆ {z | ‖ψ z‖ ≤ 1} := by
      refine closure_minimal ?_ (isClosed_le hψ_cont.norm continuous_const)
      rintro _ ⟨ha, a, rfl⟩
      have ha' : (placeOfEmb σ).valuation E a ≤ (placeOfEmb σ).valuation E 1 := by
        rw [map_one, ← v_algebraMap_eq_valuation]
        exact ha
      have h := (h_le a 1).mp ha'
      rw [map_one, norm_one] at h
      show ‖(φ (algebraMap E (LocField (placeOfEmb σ)) a) : F)‖ ≤ 1
      rwa [hφ_ext]
    exact h_sub (h_dense.open_subset_closure_inter h_open hu)
  have h_small (t : LocField (placeOfEmb σ)) (ht : Valued.v t < 1) : ‖ψ t‖ < 1 := by
    set ϖ : LocField (placeOfEmb σ) := algebraMap E (LocField (placeOfEmb σ)) π with hϖ
    have hϖv : Valued.v ϖ = exp (-1) := by rw [hϖ, v_algebraMap_eq_valuation, hπ]
    have hϖ0 : ϖ ≠ 0 := (_root_.map_ne_zero _).mpr hπ0
    have ht' : Valued.v t ≤ exp (-1) := by
      rcases eq_or_ne (Valued.v t) 0 with h0 | h0
      · rw [h0]
        exact zero_le'
      rw [← exp_log h0, exp_le_exp]
      rw [← exp_log h0, ← exp_zero, exp_lt_exp] at ht
      omega
    have hu : Valued.v (t / ϖ) ≤ 1 := by
      rw [map_div₀, hϖv]
      exact (div_le_one₀ (zero_lt_iff.mpr exp_ne_zero)).mpr ht'
    have h_split : t = t / ϖ * ϖ := (div_mul_cancel₀ t hϖ0).symm
    have hψϖ : ‖ψ ϖ‖ < 1 := by
      show ‖(φ ϖ : F)‖ < 1
      rwa [hϖ, hφ_ext]
    rw [h_split, map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h_int _ hu)).trans_lt hψϖ
  refine ⟨ψ, hψ_cont, hφ_ext, fun x ↦ (φ x).prop, ?_⟩
  refine Valuation.isEquiv_of_val_le_one fun {t} ↦ ?_
  have h_norm : (valuation.comap ψ) t ≤ 1 ↔ ‖ψ t‖ ≤ 1 := by exact_mod_cast Iff.rfl
  rw [h_norm]
  refine ⟨fun h ↦ not_lt.mp fun h1 ↦ ?_, h_int t⟩
  have hv_inv : Valued.v t⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h1
  have h2 := h_small _ hv_inv
  rw [map_inv₀, norm_inv] at h2
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [map_zero] at h1
    exact not_lt_zero' h1
  have h_pos : 0 < ‖ψ t‖ := norm_pos_iff.mpr ((_root_.map_ne_zero ψ).mpr ht0)
  exact ((inv_lt_one₀ h_pos).mp h2).not_ge h

/-- The chosen continuous extension of `σ` to the completion. -/
def placeOfEmbExtension : LocField (placeOfEmb σ) →+* F := (exists_placeOfEmb_extension σ).choose

lemma continuous_placeOfEmbExtension : Continuous (placeOfEmbExtension σ) :=
  (exists_placeOfEmb_extension σ).choose_spec.1

lemma placeOfEmbExtension_algebraMap (x : E) :
    placeOfEmbExtension σ (algebraMap E (LocField (placeOfEmb σ)) x) = σ x :=
  (exists_placeOfEmb_extension σ).choose_spec.2.1 x

lemma placeOfEmbExtension_mem_adjoin (x : LocField (placeOfEmb σ)) :
    placeOfEmbExtension σ x ∈ adjoin ℚ_[p] (Set.range σ) :=
  (exists_placeOfEmb_extension σ).choose_spec.2.2.1 x

lemma valuation_comap_placeOfEmbExtension_isEquiv :
    (valuation.comap (placeOfEmbExtension σ)).IsEquiv Valued.v :=
  (exists_placeOfEmb_extension σ).choose_spec.2.2.2

/-- The component at `placeOfEmb σ`, followed by the extension of `σ`. -/
def adeleExtension : 𝔸f E →+* F :=
  (placeOfEmbExtension σ).comp (evalAt (placeOfEmb σ))

@[simp]
lemma adeleExtension_algebraMap (x : E) : adeleExtension σ x = σ x :=
  placeOfEmbExtension_algebraMap σ x

@[fun_prop]
lemma continuous_adeleExtension : Continuous (adeleExtension σ) :=
  (continuous_placeOfEmbExtension σ).comp (continuous_evalAt _)

lemma norm_adeleExtension_eq_iff {x : 𝔸f E} (y : 𝔸f E) :
    ‖adeleExtension σ x‖ = ‖adeleExtension σ y‖ ↔ v (x (placeOfEmb σ)) = v (y (placeOfEmb σ)) :=
  NNReal.coe_inj.trans (valuation_comap_placeOfEmbExtension_isEquiv σ).eq_iff

lemma norm_adeleExtension_le_one {x : 𝔸f E} (hx : x ∈ Ô E) : ‖adeleExtension σ x‖ ≤ 1 :=
  (valuation_comap_placeOfEmbExtension_isEquiv σ).le_one_iff_le_one.mpr
    (mem_Ô.mp hx (placeOfEmb σ))

variable [IsCMField E]

/-! ### Compatibility with complex conjugation -/

omit [CharZero F] in
lemma placeOfEmb_comp_star : placeOfEmb (σ.comp conj) = star (placeOfEmb σ) := by
  refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
  rw [mem_placeOfEmb, mem_star_place, mem_placeOfEmb, coe_star_ringOfIntegers]
  rfl

lemma adeleExtension_star :
    ∀ x : 𝔸f E, adeleExtension σ (star x) = adeleExtension (σ.comp conj) x :=
  fun x ↦ by
    induction x using denseRange_algebraMap_finAdele.induction_on with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih a =>
      rw [star_algebraMap_finAdele, adeleExtension_algebraMap, adeleExtension_algebraMap]
      rfl

/-- `x ↦ ι (Φ v (conj x))`. -/
abbrev weightEmbedding {E : Type*} [Field E] [CMType E]
    (ι : ℂ →+* F) (v : InfinitePlace E) : E →+* F :=
  (ι.comp (Φ v)).comp (starRingEnd E)

end New

end PadicEmbedding

/-!
## `g · (e · f) = n`
-/

section EfgFormula

open NumberField IsDedekindDomain HeightOneSpectrum Ideal New

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [IsGalois K L] (w : FinPlace L)

instance : w.asIdeal.LiesOver (w.below K).asIdeal := ⟨rfl⟩

/-- Number of places over `w.below K` times `e · f` is `[L : K]` (the dimension of `𝓞 L / v` over
the residue field, counted factor by factor; Mathlib's form of the count). -/
lemma New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg :
    {u : FinPlace L | u.below K = w.below K}.ncard *
        (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K)) =
      Module.finrank K L := by
  set p : Ideal (𝓞 K) := (w.below K).asIdeal with hp
  have h_img : (fun u : FinPlace L ↦ u.asIdeal) '' {u | u.below K = w.below K} =
      p.primesOver (𝓞 L) := by
    ext Q
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hu).symm⟩⟩
    · rintro ⟨hQ, hQ_over⟩
      have hQ0 : Q ≠ ⊥ := by
        rintro rfl
        refine (w.below K).ne_bot ?_
        rw [← hp, hQ_over.over]
        exact under_bot (𝓞 K) (𝓞 L)
      exact ⟨⟨Q, hQ, hQ0⟩, HeightOneSpectrum.ext hQ_over.over.symm, rfl⟩
  have h_card : {u : FinPlace L | u.below K = w.below K}.ncard = (p.primesOver (𝓞 L)).ncard := by
    rw [← h_img]
    exact (Set.ncard_image_of_injective _ fun _ _ h ↦ HeightOneSpectrum.ext h).symm
  rw [h_card, ← IsGalois.card_aut_eq_finrank,
    ← p.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (𝓞 L),
    ramificationIdxIn_eq_ramificationIdx p w.asIdeal Gal(L/K),
    inertiaDegIn_eq_inertiaDeg p w.asIdeal Gal(L/K)]

end EfgFormula

end
