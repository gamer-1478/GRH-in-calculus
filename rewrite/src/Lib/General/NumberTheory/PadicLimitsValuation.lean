import Lib.GaloisRep.Main.SelmerModules
import Lib.General.Geometry.GaloisCovers
import Lib.General.NumberTheory.CoefficientRings

/-!
# ℓ-adic size: algebraicity, limits of powers, and the rate of divisibility by ℓ

Models.
* A number whose size stays bounded under every matching of `ℂ` with `ℚ̄_ℓ` is algebraic: a
  transcendental one can be matched with a transcendental of size `ℓ ^ n`.
* Roots of unity are limits of `x ^ (q ^ n)`: each `p`-th power multiplies the error `x - 1` by a
  factor `max ‖p‖ ‖x - 1‖ < 1`.
* `v(x) = -log ‖x‖ / log ℓ`, cut off at `0`; a length over a coefficient ring is the number of
  uniformiser steps times the slope `v(ϖ)`.
-/

/-! ## Bounded at every ℓ-adic matching implies algebraic -/

lemma New.isAlgebraic_of_norm_complexToCp_le {ℓ : ℕ} [Fact ℓ.Prime] {x : ℂ} {c : ℝ}
    (h_bound : ∀ ι : ℂ ≃+* PadicAlgCl ℓ, ‖complexToCp (p := ℓ) ι x‖ ≤ c) : IsAlgebraic ℚ x := by
  by_contra hx
  -- there is some transcendental `z`, as `ℚ̄_ℓ` has the cardinality of `ℂ`
  obtain ⟨z, hz⟩ : ∃ z : PadicAlgCl ℓ, ¬IsAlgebraic ℚ z := by
    by_contra! h
    have : Countable (PadicAlgCl ℓ) := Set.countable_univ_iff.1
      ((Algebraic.countable ℚ (PadicAlgCl ℓ)).mono fun w _ ↦ h w)
    obtain ⟨e⟩ := Cardinal.eq.1 (New.mk_complex_eq_mk_padicAlgCl (p := ℓ))
    have : Countable ℂ := e.injective.countable
    exact not_countable (α := ℂ) ‹_›
  -- translate it by `ℓ ^ (-n)` to make it large
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (c + ‖z‖) hℓ
  set y : PadicAlgCl ℓ := ((ℓ : PadicAlgCl ℓ) ^ n)⁻¹ + z with hy_def
  have h_big : ‖((ℓ : PadicAlgCl ℓ) ^ n)⁻¹‖ = (ℓ : ℝ) ^ n := by
    rw [norm_inv, norm_pow, New.norm_p_eq_inv (p := ℓ), inv_pow, inv_inv]
  have hcy : c < ‖y‖ := by
    have h := norm_sub_norm_le (((ℓ : PadicAlgCl ℓ) ^ n)⁻¹) (-z)
    rw [norm_neg, sub_neg_eq_add, h_big, ← hy_def] at h
    linarith
  have hy : ¬IsAlgebraic ℚ y := fun h ↦ hz <| by
    have h_rat : algebraMap ℚ (PadicAlgCl ℓ) (((ℓ : ℚ) ^ n)⁻¹) = ((ℓ : PadicAlgCl ℓ) ^ n)⁻¹ := by
      simp
    have h_int := h.isIntegral.sub
      (isIntegral_algebraMap (R := ℚ) (A := PadicAlgCl ℓ) (x := ((ℓ : ℚ) ^ n)⁻¹))
    rw [h_rat, hy_def, add_sub_cancel_left] at h_int
    exact h_int.isAlgebraic
  -- evaluation at `x` and at `y` are two embeddings of `ℚ[X]`; an isomorphism matches them
  have : Countable (Polynomial ℚ) := (Polynomial.basisMonomials ℚ).repr.injective.countable
  rw [isAlgebraic_iff_not_injective, not_not] at hx hy
  obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* PadicAlgCl ℓ, ∀ P : Polynomial ℚ,
      ι (Polynomial.aeval x P) = Polynomial.aeval y P :=
    New.exists_ringEquiv_extend New.mk_complex_eq_mk_padicAlgCl _ _ hx hy
  have h_xy : ι x = y := by simpa using hι .X
  exact hcy.not_ge (by simpa [h_xy] using h_bound ι)

namespace New

/-! ## Roots of unity as limits of integers of `K` -/

section TeichmullerLimits

open NumberField Complex IsLocalRing PadicInt QuadField AddChar ComplexConjugate Finset
variable {p : ℕ} [hp : Fact p.Prime]

instance : CharP (ResidueField (valRingCp p)) p := by
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  rw [← map_natCast (residue (valRingCp p)), residue_eq_zero_iff]
  refine (mem_maximalIdeal _).2 fun hu ↦ ?_
  have h := (valRingCp.dvd_iff_norm_le _ _).1 (isUnit_iff_dvd_one.1 hu)
  have h' : ‖((p : valRingCp p) : ℂ_[p])‖ < 1 := by push_cast; exact norm_p_lt_one (p := p)
  exact absurd (h.trans_lt h') (by simp)

/-- For `w` in the disc, `w ^ k - 1 = (1 + w + ⋯)(w - 1)` is no larger than `w - 1`. -/
lemma norm_pow_sub_one_le_norm_sub_one {w : ℂ_[p]} (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖w ^ k - 1‖ ≤ ‖w - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw

/-- One `p`-th power step: binomial expansion, `p` dividing the middle coefficients. -/
lemma norm_pow_prime_sub_one_le {u : ℂ_[p]} (hu : ‖u - 1‖ ≤ 1) :
    ‖u ^ p - 1‖ ≤ max ‖(p : ℂ_[p])‖ ‖u - 1‖ * ‖u - 1‖ := by
  obtain ⟨h, rfl⟩ : ∃ h, u = h + 1 := ⟨u - 1, by ring⟩
  rw [add_sub_cancel_right] at hu ⊢
  have h2 : 2 ≤ p := hp.out.two_le
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have h_low : ∑ k ∈ range p, h ^ k * (p.choose k : ℂ_[p])
      = (∑ k ∈ range m, h ^ (k + 1) * (p.choose (k + 1) : ℂ_[p])) + 1 := by
    rw [show range p = range (m + 1) by rw [← hm], sum_range_succ']
    simp
  have h_exp : (h + 1) ^ p - 1
      = (∑ k ∈ range m, h ^ (k + 1) * (p.choose (k + 1) : ℂ_[p])) + h ^ p := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    rw [sum_range_succ, h_low, Nat.choose_self, Nat.cast_one, mul_one]
    ring
  rw [h_exp]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk ↦ ?_
    obtain ⟨d, hd⟩ : p ∣ p.choose (k + 1) :=
      hp.out.dvd_choose_self (Nat.succ_ne_zero k) (by have := mem_range.1 hk; omega)
    rw [norm_mul, norm_pow, hd, Nat.cast_mul, norm_mul, mul_comm]
    refine mul_le_mul ?_ (pow_le_of_le_one (norm_nonneg _) hu k.succ_ne_zero) (by positivity)
      (by positivity)
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one ℂ_[p] d)).trans (le_max_left _ _)
  · rw [norm_pow]
    refine (pow_le_pow_of_le_one (norm_nonneg _) hu h2).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- If `‖u - 1‖ < 1` in `ℂ_p` and `p ∣ q`, then `u ^ q ^ n` tends to `1`: the error shrinks
geometrically. -/
lemma tendsto_pow_pow_of_norm_sub_one_lt {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) {q : ℕ} (hq : p ∣ q) :
    Filter.Tendsto (fun n : ℕ ↦ u ^ q ^ n) Filter.atTop (nhds 1) := by
  set r : ℝ := ‖u - 1‖ with hr
  set ρ : ℝ := max ‖(p : ℂ_[p])‖ r with hρ
  have hρ1 : ρ < 1 := max_lt (norm_p_lt_one (p := p)) hu
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (le_max_left _ _)
  have h_step (n : ℕ) : ‖u ^ p ^ n - 1‖ ≤ ρ ^ n * r := by
    induction n with
    | zero => simp [hr]
    | succ n ih =>
      have h_le_r : ‖u ^ p ^ n - 1‖ ≤ r :=
        ih.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hρ0 hρ1.le))
      rw [pow_succ p, pow_mul]
      refine (norm_pow_prime_sub_one_le (h_le_r.trans hu.le)).trans ?_
      rw [pow_succ' ρ, mul_assoc]
      exact mul_le_mul (max_le_max le_rfl h_le_r) ih (norm_nonneg _) hρ0
  have hu1 : ‖u‖ ≤ 1 :=
    calc ‖u‖ = ‖(u - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ max ‖u - 1‖ ‖(1 : ℂ_[p])‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le hu.le norm_one.le
  obtain ⟨m, rfl⟩ := hq
  have h_bound (n : ℕ) : ‖u ^ (p * m) ^ n - 1‖ ≤ ρ ^ n * r := by
    rw [mul_pow, pow_mul]
    refine (norm_pow_sub_one_le_norm_sub_one ?_ _).trans (h_step n)
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) h_bound ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const r

/-- If `x` and `y` in the disc have the same residue, `‖y‖ = 1`, `p ∣ q` and `y ^ q ^ n = y`, then
`x ^ q ^ n → y`: write `x ^ q ^ n = y · (x / y) ^ q ^ n`. -/
lemma tendsto_pow_pow_of_residue_eq {q : ℕ} (hq : p ∣ q) {x y : valRingCp p}
    (hxy : residue (valRingCp p) x = residue (valRingCp p) y) (hy : ‖y.val‖ = 1)
    (hy_fixed : ∀ n : ℕ, y.val ^ q ^ n = y.val) :
    Filter.Tendsto (fun n : ℕ ↦ x.val ^ q ^ n) Filter.atTop (nhds y.val) := by
  have hy0 : y.val ≠ 0 := fun h ↦ by simp [h] at hy
  have h_close : ‖x.val - y.val‖ < 1 := residue_eq_iff_valuation_sub_lt_one.1 hxy
  have hu : ‖x.val / y.val - 1‖ < 1 := by
    rw [div_sub_one hy0, norm_div, hy, div_one]; exact h_close
  have h_lim := (tendsto_pow_pow_of_norm_sub_one_lt hu hq).const_mul y.val
  rw [mul_one] at h_lim
  refine h_lim.congr fun n ↦ ?_
  rw [div_pow, hy_fixed, mul_div_cancel₀ _ hy0]

variable (d : ℕ) [PrimeSevenModEight d]

lemma I_mul_sqrt_mem_quadInt : I * √d ∈ quadInt d := ⟨sqrtNegDInt d, by simp [two_mul]⟩

/-- An element `z` of a field of characteristic `p` with `z ^ q_p = z` is the image of an integer
of `K = ℚ(√-d)` whose conjugate has image `z ^ p`. In the inert case write `z = a + b δ` with
`δ = √-d`, where `a = (z + z ^ p) / 2` and `b = (z - z ^ p) / (2δ)` lie in the prime field. -/
lemma QuadField.exists_map_eq_and_map_star_eq_pow {k : Type*} [Field k] [CharP k p]
    (φ : 𝓞 (QuadField d) →+* k) (z : k) (hz_pow : z ^ primeNorm d p = z) :
    ∃ a : 𝓞 (QuadField d), φ a = z ∧ φ (star a) = z ^ p := by
  have prime_field (x : k) (hx : x ^ p = x) : ∃ n : ℤ, (n : k) = x :=
    (mem_bot_iff_intCast p k).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 hx)
  by_cases h_inert : chiK d p = -1
  swap
  · obtain ⟨n, hn⟩ := prime_field z (by simpa [primeNorm, h_inert] using hz_pow)
    refine ⟨n, by simpa using hn, ?_⟩
    rw [star_intCast, map_intCast, ← hn, ← frobenius_def, map_intCast]
  have hp2 : p ≠ 2 := fun h ↦ by simp [h, chiK_two] at h_inert
  have h2 : (2 : k) ≠ 0 := fun h ↦ by
    have h' : ((2 : ℕ) : k) = 0 := by simpa using h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((CharP.cast_eq_zero_iff k p 2).1 h'))
  set δ := φ (sqrtNegDInt d) with hδ_def
  have hδ_pow : δ ^ (p - 1) = -1 := by
    rw [← chiK_eq_pow_of_sq_eq_neg hp2 (map_sqrtNegDInt_sq φ), h_inert]; simp
  have hδ0 : δ ≠ 0 := fun h ↦ by
    rw [h, zero_pow (by have := hp.out.one_lt; omega)] at hδ_pow
    exact one_ne_zero (neg_eq_zero.1 hδ_pow.symm)
  have hδF : frobenius k p δ = -δ := by
    rw [frobenius_def, ← pow_sub_one_mul hp.out.ne_zero, hδ_pow, neg_one_mul]
  have hzF : frobenius k p (frobenius k p z) = z := by
    simp only [frobenius_def, ← pow_mul, ← sq]
    simpa [primeNorm, h_inert] using hz_pow
  obtain ⟨a, ha⟩ := prime_field ((z + frobenius k p z) / 2) (by
    rw [← frobenius_def, map_div₀, map_add, hzF, map_ofNat, add_comm])
  obtain ⟨b, hb⟩ := prime_field ((z - frobenius k p z) / (2 * δ)) (by
    rw [← frobenius_def, map_div₀, map_sub, hzF, map_mul, map_ofNat, hδF, mul_neg, div_neg,
      ← neg_div, neg_sub])
  have h_star : star (sqrtNegDInt d) = -sqrtNegDInt d := by
    show star (2 * betaK d - 1) = -(2 * betaK d - 1)
    rw [star_sub, star_mul', star_ofNat, star_one, star_betaK]; ring
  have h_bδ : (b : k) * δ = (z - frobenius k p z) / 2 := by
    rw [hb]; field_simp
  refine ⟨a + b * sqrtNegDInt d, ?_, ?_⟩
  · rw [map_add, map_mul, map_intCast, map_intCast, ← hδ_def, h_bδ, ha]
    field_simp
    ring
  · rw [star_add, star_mul', star_intCast, star_intCast, h_star, map_add, map_mul, map_neg,
      map_intCast, map_intCast, ← hδ_def, mul_neg, h_bδ, ha, ← frobenius_def]
    field_simp
    ring

variable [PadicPlace p]

omit [PrimeSevenModEight d] in
lemma map_I_mul_sqrt_sq : ιₚ (I * √d) ^ 2 = -d := by
  simpa using congrArg (fun w : QuadField d ↦ ιₚ (w : ℂ)) (sqrtNegD_sq d)

/-- The closure in `ℂ_p²` of the set of images under `ιₚ` of the pairs `(α, α ᾱ)`, with `α` an
integer of `K = ℚ(√-d)`. -/
def normPairClosure : Set (ℂ_[p] × ℂ_[p]) := closure {(ιₚ a, ιₚ (a * conj a)) | a ∈ quadInt d}

/-- A unit `ζ` of the disc with `ζ ^ q_p = ζ` is the limit of the integers `a ^ q_p ^ n`, and the
norms `α ᾱ` tend to `ζ ^ (p + 1)`. -/
lemma mem_normPairClosure_of_pow_eq {ζ : ℂ_[p]} (hζ_norm : ‖ζ‖ = 1)
    (hζ_pow : ζ ^ primeNorm d p = ζ) : (ζ, ζ ^ (p + 1)) ∈ normPairClosure d := by
  let φ : 𝓞 (QuadField d) →+* valRingCp p :=
    ((ιₚ.domRestrict (QuadField d)).comp (algebraMap _ _)).codRestrict (valRingCp p)
      (norm_ringOfIntegers_le (ιₚ.domRestrict (QuadField d)))
  let z : valRingCp p := ⟨ζ, hζ_norm.le⟩
  obtain ⟨a, ha, ha_star⟩ := exists_map_eq_and_map_star_eq_pow (p := p) d
    ((residue (valRingCp p)).comp φ) (residue (valRingCp p) z)
    (by rw [← map_pow]; exact congrArg _ (Subtype.ext hζ_pow))
  have hq : p ∣ primeNorm d p := by
    unfold primeNorm; split
    exacts [dvd_pow_self p two_ne_zero, dvd_rfl]
  have h_fix (n : ℕ) : ζ ^ primeNorm d p ^ n = ζ := by
    induction n with
    | zero => rw [pow_zero, pow_one]
    | succ n ih => rw [pow_succ, pow_mul, ih, hζ_pow]
  have h_one := tendsto_pow_pow_of_residue_eq (x := φ a) (y := z) hq ha hζ_norm h_fix
  have h_conj := tendsto_pow_pow_of_residue_eq (x := φ (star a)) (y := z ^ p) hq
    (by simpa [map_pow] using ha_star)
    (by simp [z, hζ_norm])
    (fun n ↦ by
      change (ζ ^ p) ^ primeNorm d p ^ n = ζ ^ p
      rw [pow_right_comm, h_fix])
  have h_lim := h_one.prodMk_nhds (h_one.mul h_conj)
  rw [show (z.val, z.val * (z ^ p).val) = (ζ, ζ ^ (p + 1)) by simp [z, pow_succ']] at h_lim
  refine mem_closure_of_tendsto h_lim (Filter.Eventually.of_forall fun n ↦ ?_)
  refine ⟨((a ^ primeNorm d p ^ n : 𝓞 (QuadField d)) : QuadField d),
    ⟨a ^ primeNorm d p ^ n, rfl⟩, ?_⟩
  simp [φ, RingHom.codRestrict, mul_pow]

end TeichmullerLimits

/-! ## The rate of divisibility by ℓ -/

section Valuation

open IsDiscreteValuationRing Real ENNReal NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

lemma ellVal_of_ne_zero (hx : x ≠ 0) : ellVal x = ENNReal.ofReal (-logb ℓ ‖x‖) := by
  simp [ellVal, hx]

/-- `‖x‖ = ℓ ^ (-w)` for `w = -log_ℓ ‖x‖`. -/
lemma norm_eq_rpow_neg_logb (hx : x ≠ 0) : ‖x‖ = (ℓ : ℝ) ^ (-(-logb ℓ ‖x‖)) := by
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  rw [neg_neg, Real.rpow_logb (by positivity) hℓ.ne' (norm_pos_iff.2 hx)]

/-- For `‖y‖ ≤ 1`, `v(x) ≤ c + v(y)` compares exponents of `ℓ`. -/
lemma ellVal_le_add_iff (hy : ‖y‖ ≤ 1) :
    ellVal x ≤ c + ellVal y ↔ ℓ ^ (-c.toReal) * ‖y‖ ≤ ‖x‖ := by
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain rfl | hy0 := eq_or_ne y 0
  · simp [ellVal]
  obtain rfl | hx0 := eq_or_ne x 0
  · have : 0 < ‖y‖ := norm_pos_iff.2 hy0
    simpa [ellVal, hy0] using (by positivity : 0 < (ℓ : ℝ) ^ (-c.toReal) * ‖y‖)
  rw [ellVal_of_ne_zero hx0, ellVal_of_ne_zero hy0]
  have ex := norm_eq_rpow_neg_logb hx0
  have ey := norm_eq_rpow_neg_logb hy0
  have hb : 0 ≤ -logb ℓ ‖y‖ := neg_nonneg.2 (logb_nonpos hℓ (norm_nonneg _) hy)
  generalize -logb ℓ ‖x‖ = a at ex ⊢
  generalize -logb ℓ ‖y‖ = b at ey hb ⊢
  rw [ex, ey, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add c.coe_nonneg hb,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg c.coe_nonneg hb),
    ← Real.rpow_add (by positivity), Real.rpow_le_rpow_left_iff hℓ]
  constructor <;> intro h <;> linarith

lemma ellVal_le_iff : ellVal x ≤ c ↔ ℓ ^ (-c.toReal) ≤ ‖x‖ := by
  simpa [ellVal] using ellVal_le_add_iff norm_one.le

lemma Selmer.dvd_iff_ellVal_le {x y : intQpBar ℓ} : x ∣ y ↔ ellVal x.val ≤ ellVal y.val :=
  calc x ∣ y ↔ ‖y.val‖ ≤ ‖x.val‖ := (Valuation.integer.integers _).dvd_iff_le
    _ ↔ _ := by simpa using (ellVal_le_add_iff (x := x.val) (c := 0) y.prop).symm

lemma ellVal_le_ellVal (h_le : ‖y‖ ≤ ‖x‖) : ellVal x ≤ ellVal y := by
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain rfl | hy0 := eq_or_ne y 0
  · simp [ellVal]
  have hx0 : x ≠ 0 := norm_pos_iff.1 ((norm_pos_iff.2 hy0).trans_le h_le)
  rw [ellVal_of_ne_zero hx0, ellVal_of_ne_zero hy0]
  exact ENNReal.ofReal_le_ofReal
    (neg_le_neg (logb_le_logb_of_le hℓ (norm_pos_iff.2 hy0) h_le))

lemma ellVal_mul_le : ellVal (x * y) ≤ ellVal x + ellVal y := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal]
  obtain rfl | hy := eq_or_ne y 0
  · simp [ellVal]
  rw [ellVal_of_ne_zero hx, ellVal_of_ne_zero hy, ellVal_of_ne_zero (mul_ne_zero hx hy),
    norm_mul, logb_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy), neg_add]
  exact ofReal_add_le

@[simp]
lemma ellVal_pow (k : ℕ) : ellVal (x ^ k) = k * ellVal x := by
  obtain rfl | hk := eq_or_ne k 0
  · simp [ellVal]
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal, hk]
  rw [ellVal_of_ne_zero (pow_ne_zero k hx), ellVal_of_ne_zero hx, norm_pow, logb_pow, ← mul_neg,
    ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]

@[simp]
lemma ellVal_ell : ellVal (ℓ : PadicAlgCl ℓ) = 1 := by
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  have h0 : (ℓ : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  rw [ellVal_of_ne_zero h0, norm_p_eq_inv (p := ℓ), logb_inv, neg_neg,
    logb_self_eq_one hℓ, ENNReal.ofReal_one]

/-- Write `n = ℓ ^ a · m`: the factor `m` has size `1`. -/
lemma ellVal_natCast {n : ℕ} (hn : n ≠ 0) : ellVal (ℓ := ℓ) n = padicValNat ℓ n := by
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.ne_one
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
  have h_val : padicValNat ℓ (ℓ ^ a * m) = a := by
    rw [padicValNat.mul (pow_ne_zero _ hℓ.ne_zero) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm, add_zero]
  have h_unit : ‖(m : PadicAlgCl ℓ)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.2 (hℓ.coprime_iff_not_dvd.2 hm)
  have h_norm : ‖((ℓ ^ a * m : ℕ) : PadicAlgCl ℓ)‖ = ‖(ℓ : PadicAlgCl ℓ) ^ a‖ := by
    push_cast; rw [norm_mul, h_unit, mul_one]
  rw [le_antisymm (ellVal_le_ellVal h_norm.ge) (ellVal_le_ellVal h_norm.le), ellVal_pow,
    ellVal_ell, mul_one, h_val]

namespace CoeffRing

lemma isUnit_iff_norm_eq_one (x : ↑O) : IsUnit x ↔ ‖x.val‖ = 1 := by
  rw [isUnit_iff_dvd_one, dvd_iff_norm_le]
  change ‖(1 : PadicAlgCl ℓ)‖ ≤ ‖x.val‖ ↔ _
  rw [norm_one]
  exact ⟨fun h ↦ le_antisymm (norm_le_one x) h, fun h ↦ h.ge⟩

variable (O) in
/-- A chosen uniformiser of the discrete valuation ring `O`. -/
protected noncomputable def uniformizer : ↑O := (exists_irreducible O).choose

variable (O) in
lemma irreducible_uniformizer : Irreducible O.uniformizer := (exists_irreducible O).choose_spec

/-- Normalised length: `n` uniformiser steps of slope `v(ϖ)` each. -/
noncomputable def normLength : ℕ∞ →+ ℝ≥0∞ where
  toFun n := (n : ℝ≥0∞) * ellVal O.uniformizer.val
  map_zero' := by simp
  map_add' a b := by simp [add_mul]

lemma normLength_top : O.normLength ⊤ = ∞ := by
  have hϖ := O.irreducible_uniformizer
  have h_lt : ‖O.uniformizer.val‖ < 1 := (norm_le_one _).lt_of_ne
    (mt (isUnit_iff_norm_eq_one _).2 hϖ.not_isUnit)
  have h_slope : ellVal O.uniformizer.val ≠ 0 := by
    intro h
    have h1 : ellVal O.uniformizer.val ≤ ((0 : NNReal) : ℝ≥0∞) := by simp [h]
    rw [ellVal_le_iff] at h1
    exact absurd (h1.trans_lt h_lt) (by simp)
  change (⊤ : ℝ≥0∞) * _ = ⊤
  exact ENNReal.top_mul h_slope

lemma normLength_natCast (n : ℕ) :
    O.normLength n = n * ENNReal.ofReal (-logb ℓ ‖O.uniformizer.val‖) := by
  have h0 : O.uniformizer.val ≠ 0 := fun h ↦
    O.irreducible_uniformizer.ne_zero (Subtype.ext h)
  rw [← ellVal_of_ne_zero h0]
  change ((n : ℕ∞) : ℝ≥0∞) * _ = _
  rw [ENat.toENNReal_coe]

@[simp]
lemma normLength_addVal (x : ↑O) : O.normLength (addVal O x) = ellVal x.val := by
  have hϖ : Irreducible O.uniformizer := O.irreducible_uniformizer
  obtain rfl | hx := eq_or_ne x 0
  · rw [addVal_zero, normLength_top]
    exact (show ellVal (0 : PadicAlgCl ℓ) = ⊤ by simp [ellVal]).symm
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  have h_norm : ‖(u * O.uniformizer ^ n : ↑O).val‖ = ‖O.uniformizer.val ^ n‖ := by
    change ‖(u : ↑O).val * O.uniformizer.val ^ n‖ = _
    rw [norm_mul, (isUnit_iff_norm_eq_one _).1 u.isUnit, one_mul]
  rw [addVal_def' u hϖ n,
    le_antisymm (ellVal_le_ellVal h_norm.ge) (ellVal_le_ellVal h_norm.le), ellVal_pow]
  change ((n : ℕ∞) : ℝ≥0∞) * _ = _
  rw [ENat.toENNReal_coe]

lemma normLength_natCast_of_irreducible {ϖ : ↑O} (hϖ : Irreducible ϖ) (n : ℕ) :
    O.normLength n = n * ellVal ϖ.val := by
  rw [← hϖ.addVal_pow n, normLength_addVal, SubmonoidClass.coe_pow, ellVal_pow]

@[simp]
lemma normLength_natCast_mul (k : ℕ) (g : ℕ∞) : O.normLength (k * g) = k * O.normLength g := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

@[gcongr]
lemma normLength_mono : Monotone O.normLength := fun a b hab ↦ by
  obtain ⟨c, rfl⟩ := le_iff_exists_add.1 hab
  rw [map_add]; exact le_self_add

lemma eventually_exists_isPrimitiveRoot (k : ℕ) [NeZero k] :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∃ ζ : ↑O, IsPrimitiveRoot ζ k := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) k
  have h_norm : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (NeZero.ne k)).1
    (by rw [← norm_pow, hζ.pow_eq_one, norm_one])
  filter_upwards [eventually_mem h_norm.le] with O hO
  exact ⟨⟨ζ, hO⟩, .coe_submonoidClass_iff.1 hζ⟩

/-- Quotients are finite by counting coordinate vectors: if `ℓ ^ m ∈ I`, every element of `O / I`
is `∑ cᵢ gᵢ` with `c ∈ (ℤ / ℓ ^ m)ⁿ`. -/
noncomputable instance : PadicIntegerRing O ℓ where
  finiteQuotient {I} hI := by
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := ℤ_[ℓ]) (M := O)
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    have ha_pos : 0 < ‖a.val‖ := norm_pos_iff.2 fun h ↦ ha0 (Subtype.ext h)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ha_pos (norm_p_lt_one (p := ℓ) (F := PadicAlgCl ℓ))
    have h_mem : (ℓ : ↑O) ^ m ∈ I := I.mem_of_dvd
      ((dvd_iff_norm_le _ _).2 (by push_cast; rw [norm_pow]; exact hm.le)) ha
    have : NeZero (ℓ ^ m) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    refine Finite.of_surjective (fun c : Fin n → ZMod (ℓ ^ m) ↦
      Ideal.Quotient.mk I (∑ i, (c i).val • g i)) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[ℓ]).1
      (hg ▸ Submodule.mem_top : x ∈ Submodule.span ℤ_[ℓ] (Set.range g))
    refine ⟨fun i ↦ ((z i).appr m : ZMod (ℓ ^ m)), Ideal.Quotient.eq.2 ?_⟩
    rw [← Finset.sum_sub_distrib]
    refine I.sum_mem fun i _ ↦ ?_
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m (z i))
    rw [ZMod.val_natCast_of_lt ((z i).appr_lt m), ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← sub_smul,
      show (((z i).appr m : ℕ) : ℤ_[ℓ]) - z i = -((ℓ : ℤ_[ℓ]) ^ m * w) by rw [← hw]; ring,
      neg_smul, mul_smul, Algebra.smul_def, map_pow, map_natCast]
    exact I.neg_mem (I.mul_mem_right _ h_mem)

end CoeffRing

end Valuation

end New
