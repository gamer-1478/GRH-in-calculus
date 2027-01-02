import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.Shimura.ComplexTheta.DimensionFormula

/-!
# The sigma function as a q-product, Liouville identities, lattice invariants, CM data

Model. Write the lattice as `a (ℤτ + ℤ)` with `Im τ > 0`, `q = e^{2πiτ}`. The sigma function is the
explicit entire function

  `σ(z) = a e^{π (z/a)² / (2 Im τ)} (e^{πiw} - e^{-πiw}) F(u) F(1/u) / (2πi F(1)²)`,
  `w = z/a`, `u = e^{2πiw}`, `F(u) = ∏_{n ≥ 1} (1 - qⁿ u)`.

Its zeros are read off the factors. Addition, duplication and the surjectivity of `(℘, ℘')` come from
Liouville's theorem; uniformisation from the open mapping theorem for `g / Δ`.
-/

noncomputable section

/-! ## The q-product -/

section QProduct

open Complex ComplexConjugate
open scoped Real

namespace New

/-- `∏_{n ≥ 1} (1 - qⁿ u)`. -/
def qTail (q u : ℂ) : ℂ := ∏' n : ℕ, (1 + -(q ^ (n + 1) * u))

lemma summable_qTail {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    Summable fun n : ℕ ↦ ‖-(q ^ (n + 1) * u)‖ := by
  simp only [norm_neg, norm_mul, norm_pow]
  exact ((summable_nat_add_iff 1).2
    (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_right _

lemma multipliable_qTail {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    Multipliable fun n : ℕ ↦ 1 + -(q ^ (n + 1) * u) :=
  multipliable_one_add_of_summable (summable_qTail hq u)

lemma differentiable_qTail {q : ℂ} (hq : ‖q‖ < 1) : Differentiable ℂ (qTail q) := by
  intro u₀
  have h := hasProdLocallyUniformlyOn_nat_one_add (f := fun (n : ℕ) (u : ℂ) ↦ -(q ^ (n + 1) * u))
    (K := Metric.ball (0 : ℂ) (‖u₀‖ + 1)) Metric.isOpen_ball
    (u := fun n : ℕ ↦ ‖q‖ ^ (n + 1) * (‖u₀‖ + 1))
    (((summable_nat_add_iff 1).2
      (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_right _)
    (.of_forall fun n x hx ↦ by
      rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le (by positivity))
    (fun n ↦ by fun_prop)
  have hd : DifferentiableOn ℂ (qTail q) (Metric.ball (0 : ℂ) (‖u₀‖ + 1)) :=
    h.differentiableOn (.of_forall fun _ ↦ by
      simpa [Finset.prod_fn] using
        DifferentiableOn.finsetProd (fun _ _ ↦ by fun_prop)) Metric.isOpen_ball
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [mem_ball_zero_iff]))

/-- The functional equation `F(u) = (1 - qu) F(qu)`. -/
lemma qTail_eq_mul {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    qTail q u = (1 - q * u) * qTail q (q * u) := by
  have hshift : (fun n : ℕ ↦ 1 + -(q ^ (n + 1 + 1) * u)) =
      fun n : ℕ ↦ 1 + -(q ^ (n + 1) * (q * u)) := funext fun n ↦ by ring
  have hm : Multipliable fun n : ℕ ↦ 1 + -(q ^ (n + 1 + 1) * u) := by
    rw [hshift]; exact multipliable_qTail hq (q * u)
  rw [qTail, tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + -(q ^ (n + 1) * u)) hm, hshift]
  simp only [qTail, zero_add, pow_one, ← sub_eq_add_neg]

lemma qTail_eq_zero_iff {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    qTail q u = 0 ↔ ∃ n : ℕ, q ^ (n + 1) * u = 1 := by
  constructor
  · intro h0
    by_contra! h
    exact tprod_one_add_ne_zero_of_summable (f := fun n : ℕ ↦ -(q ^ (n + 1) * u))
      (fun n h' ↦ h n (by linear_combination -h')) (summable_qTail hq u) h0
  · rintro ⟨n, hn⟩
    exact tprod_of_exists_eq_zero ⟨n, by rw [hn, add_neg_cancel]⟩

lemma qTail_one_ne_zero {q : ℂ} (hq : ‖q‖ < 1) : qTail q 1 ≠ 0 := by
  rw [Ne, qTail_eq_zero_iff hq]
  rintro ⟨n, hn⟩
  rw [mul_one] at hn
  have h1 : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq n.succ_ne_zero
  rw [← norm_pow, hn, norm_one] at h1
  exact lt_irrefl _ h1

/-- `q = e^{2πiτ}`. -/
def qOf (τ : ℂ) : ℂ := exp (2 * π * I * τ)

lemma norm_qOf_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖qOf τ‖ < 1 := by
  rw [qOf, norm_exp, Real.exp_lt_one_iff]
  have : (2 * π * I * τ).re = -(2 * Real.pi * τ.im) := by simp [mul_re, mul_im]
  rw [this, neg_lt_zero]
  exact mul_pos Real.two_pi_pos hτ

/-- The odd theta product `(e^{πiw} - e^{-πiw}) F(u) F(1/u)`, `u = e^{2πiw}`. -/
def thetaProd (τ w : ℂ) : ℂ :=
  (exp (π * I * w) - exp (-(π * I * w))) * qTail (qOf τ) (exp (2 * π * I * w)) *
    qTail (qOf τ) (exp (-(2 * π * I * w)))

lemma differentiable_thetaProd {τ : ℂ} (hτ : 0 < τ.im) : Differentiable ℂ (thetaProd τ) := by
  have hF := differentiable_qTail (norm_qOf_lt_one hτ)
  have a : Differentiable ℂ fun w : ℂ ↦ exp (π * I * w) - exp (-(π * I * w)) := by fun_prop
  have b : Differentiable ℂ fun w : ℂ ↦ qTail (qOf τ) (exp (2 * π * I * w)) :=
    hF.comp (by fun_prop)
  have c : Differentiable ℂ fun w : ℂ ↦ qTail (qOf τ) (exp (-(2 * π * I * w))) :=
    hF.comp (by fun_prop)
  exact (a.mul b).mul c

lemma thetaProd_neg (τ w : ℂ) : thetaProd τ (-w) = -thetaProd τ w := by
  simp only [thetaProd, mul_neg, neg_neg]
  ring

lemma thetaProd_add_one (τ w : ℂ) : thetaProd τ (w + 1) = -thetaProd τ w := by
  have h1 : exp (π * I * (w + 1)) = -exp (π * I * w) := by
    rw [mul_add, mul_one, exp_add, exp_pi_mul_I, mul_neg_one]
  have h2 : exp (-(π * I * (w + 1))) = -exp (-(π * I * w)) := by
    rw [exp_neg, h1, inv_neg, ← exp_neg]
  have h3 : exp (2 * π * I * (w + 1)) = exp (2 * π * I * w) := by
    rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  have h4 : exp (-(2 * π * I * (w + 1))) = exp (-(2 * π * I * w)) := by
    rw [exp_neg, h3, ← exp_neg]
  rw [thetaProd, thetaProd, h1, h2, h3, h4]
  ring

lemma thetaProd_add_tau {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    thetaProd τ (w + τ) = -(exp (-(π * I * τ) - 2 * π * I * w)) * thetaProd τ w := by
  have hq := norm_qOf_lt_one hτ
  set A : ℂ := exp (π * I * w) with hA
  set B : ℂ := exp (π * I * τ) with hB
  have hA0 : A ≠ 0 := exp_ne_zero _
  have hB0 : B ≠ 0 := exp_ne_zero _
  have hu : exp (2 * π * I * w) = A ^ 2 := by
    rw [hA, sq, ← exp_add]; congr 1; ring
  have hQ : qOf τ = B ^ 2 := by
    rw [qOf, hB, sq, ← exp_add]; congr 1; ring
  have h1 : exp (π * I * (w + τ)) = A * B := by rw [mul_add, exp_add]
  have h2 : exp (2 * π * I * (w + τ)) = B ^ 2 * A ^ 2 := by
    have hq2 : exp (2 * π * I * τ) = B ^ 2 := by rw [← hQ]; rfl
    rw [mul_add, exp_add, hu, hq2, mul_comm]
  have h3 : exp (-(π * I * τ) - 2 * π * I * w) = B⁻¹ * (A ^ 2)⁻¹ := by
    rw [sub_eq_add_neg, exp_add, exp_neg, exp_neg, hu]
  have e1 : qTail (qOf τ) (A ^ 2) = (1 - B ^ 2 * A ^ 2) * qTail (qOf τ) (B ^ 2 * A ^ 2) := by
    rw [qTail_eq_mul hq, hQ]
  have e2 : qTail (qOf τ) ((B ^ 2 * A ^ 2)⁻¹) =
      (1 - (A ^ 2)⁻¹) * qTail (qOf τ) ((A ^ 2)⁻¹) := by
    have h : qOf τ * (B ^ 2 * A ^ 2)⁻¹ = (A ^ 2)⁻¹ := by
      rw [hQ]; field_simp
    rw [qTail_eq_mul hq, h]
  rw [thetaProd, thetaProd, h1, h3, exp_neg (2 * π * I * (w + τ)), h2,
    exp_neg (2 * π * I * w), hu, e1, e2, exp_neg (π * I * w), exp_neg (π * I * (w + τ)), h1, ← hA]
  field_simp <;> ring

lemma thetaProd_eq_zero_iff {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    thetaProd τ w = 0 ↔ ∃ m n : ℤ, w = m * τ + n := by
  have hq := norm_qOf_lt_one hτ
  have hq0 : qOf τ ≠ 0 := exp_ne_zero _
  set u : ℂ := exp (2 * π * I * w) with hu
  have hu0 : u ≠ 0 := exp_ne_zero _
  have hinv : exp (-(2 * π * I * w)) = u⁻¹ := exp_neg _
  have hfirst : exp (π * I * w) - exp (-(π * I * w)) = 0 ↔ u = 1 := by
    have h2 : u = exp (π * I * w) * exp (π * I * w) := by
      rw [hu, ← exp_add]; congr 1; ring
    rw [sub_eq_zero, exp_neg, h2]
    exact ⟨fun h ↦ by nth_rw 2 [h]; exact mul_inv_cancel₀ (exp_ne_zero _),
      fun h ↦ eq_inv_of_mul_eq_one_left h⟩
  have key : thetaProd τ w = 0 ↔ ∃ k : ℤ, u = qOf τ ^ k := by
    rw [thetaProd, ← hu, hinv, mul_eq_zero, mul_eq_zero, hfirst, qTail_eq_zero_iff hq,
      qTail_eq_zero_iff hq]
    constructor
    · rintro ((h | ⟨n, hn⟩) | ⟨n, hn⟩)
      · exact ⟨0, by simpa using h⟩
      · refine ⟨-((n + 1 : ℕ) : ℤ), ?_⟩
        rw [zpow_neg, zpow_natCast]
        exact eq_inv_of_mul_eq_one_right hn
      · refine ⟨((n + 1 : ℕ) : ℤ), ?_⟩
        rw [zpow_natCast]
        exact ((mul_inv_eq_one₀ hu0).1 hn).symm
    · rintro ⟨k, hk⟩
      obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
      · cases n with
        | zero => exact .inl (.inl (by simpa using hk))
        | succ n =>
          rw [zpow_natCast] at hk
          exact .inr ⟨n, by rw [← hk, mul_inv_cancel₀ hu0]⟩
      · cases n with
        | zero => exact .inl (.inl (by simpa using hk))
        | succ n =>
          rw [zpow_neg, zpow_natCast] at hk
          exact .inl (.inr ⟨n, by rw [hk, mul_inv_cancel₀ (pow_ne_zero _ hq0)]⟩)
  rw [key]
  refine exists_congr fun k ↦ ?_
  rw [hu, qOf, ← exp_int_mul, exp_eq_exp_iff_exists_int]
  refine exists_congr fun n ↦ ?_
  have h : (k : ℂ) * (2 * π * I * τ) + n * (2 * π * I) = 2 * π * I * (k * τ + n) := by ring
  rw [h]
  exact ⟨fun h' ↦ mul_left_cancel₀ two_pi_I_ne_zero h', fun h' ↦ by rw [h']⟩

lemma hasDerivAt_thetaProd_zero {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (thetaProd τ) (2 * π * I * qTail (qOf τ) 1 ^ 2) 0 := by
  have hF := differentiable_qTail (norm_qOf_lt_one hτ)
  set s : ℂ → ℂ := fun w ↦ exp (π * I * w) - exp (-(π * I * w)) with hs_def
  set G : ℂ → ℂ := fun w ↦
    qTail (qOf τ) (exp (2 * π * I * w)) * qTail (qOf τ) (exp (-(2 * π * I * w))) with hG_def
  have hs : HasDerivAt s (π * I + π * I) 0 := by
    have h1 := (hasDerivAt_id (0 : ℂ)).const_mul (π * I)
    have := h1.cexp.sub h1.neg.cexp
    simpa [hs_def] using this
  have b : Differentiable ℂ fun w : ℂ ↦ qTail (qOf τ) (exp (2 * π * I * w)) :=
    hF.comp (by fun_prop)
  have c : Differentiable ℂ fun w : ℂ ↦ qTail (qOf τ) (exp (-(2 * π * I * w))) :=
    hF.comp (by fun_prop)
  have hG : Differentiable ℂ G := b.mul c
  have e : thetaProd τ = fun w ↦ s w * G w :=
    funext fun w ↦ by simp only [thetaProd, hs_def, hG_def, mul_assoc]
  rw [e]
  refine (hs.mul (hG 0).hasDerivAt).congr_deriv ?_
  have s0 : s 0 = 0 := by simp [hs_def]
  have G0 : G 0 = qTail (qOf τ) 1 ^ 2 := by simp [hG_def, sq]
  rw [s0, G0]
  ring

/-- The sigma function of the lattice `a (ℤτ + ℤ)`, written out. -/
def sigmaProd (a τ z : ℂ) : ℂ :=
  a * exp (π * (z / a) ^ 2 / (2 * τ.im)) * thetaProd τ (z / a) /
    (2 * π * I * qTail (qOf τ) 1 ^ 2)

lemma differentiable_sigmaProd (a : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ (sigmaProd a τ) := by
  have h : Differentiable ℂ fun z : ℂ ↦ thetaProd τ (z / a) :=
    (differentiable_thetaProd hτ).comp (by fun_prop)
  have e : Differentiable ℂ fun z : ℂ ↦ a * exp (π * (z / a) ^ 2 / (2 * τ.im)) := by fun_prop
  exact (e.mul h).div_const _

lemma sigmaProd_neg (a τ z : ℂ) : sigmaProd a τ (-z) = -sigmaProd a τ z := by
  simp only [sigmaProd, neg_div, thetaProd_neg, neg_sq]
  ring

lemma hasDerivAt_sigmaProd_zero {a τ : ℂ} (ha : a ≠ 0) (hτ : 0 < τ.im) :
    HasDerivAt (sigmaProd a τ) 1 0 := by
  have hc : 2 * π * I * qTail (qOf τ) 1 ^ 2 ≠ 0 :=
    mul_ne_zero two_pi_I_ne_zero (pow_ne_zero _ (qTail_one_ne_zero (norm_qOf_lt_one hτ)))
  have h1 : HasDerivAt (fun z : ℂ ↦ z / a) (1 / a) 0 := (hasDerivAt_id (0 : ℂ)).div_const a
  have hΘ : HasDerivAt (fun z : ℂ ↦ thetaProd τ (z / a))
      (2 * π * I * qTail (qOf τ) 1 ^ 2 * (1 / a)) 0 :=
    (hasDerivAt_thetaProd_zero hτ).comp_of_eq 0 h1 (by simp)
  have hE := (((h1.pow 2).const_mul (π : ℂ)).div_const (2 * (τ.im : ℂ))).cexp.const_mul a
  have := (hE.mul hΘ).div_const (2 * π * I * qTail (qOf τ) 1 ^ 2)
  refine this.congr_deriv ?_
  have t0 : thetaProd τ 0 = 0 := (thetaProd_eq_zero_iff hτ 0).2 ⟨0, 0, by simp⟩
  rw [div_eq_one_iff_eq hc]
  simp [t0, Pi.pow_apply]
  all_goals field_simp

lemma sigmaProd_add_one {a : ℂ} (ha : a ≠ 0) (τ z : ℂ) :
    sigmaProd a τ (z + a) =
      -(exp (π * (z / a) / τ.im + π / (2 * τ.im))) * sigmaProd a τ z := by
  have hw : (z + a) / a = z / a + 1 := by rw [add_div, div_self ha]
  have hE : exp (π * (z / a + 1) ^ 2 / (2 * τ.im)) =
      exp (π * (z / a) / τ.im + π / (2 * τ.im)) * exp (π * (z / a) ^ 2 / (2 * τ.im)) := by
    rw [← exp_add]; congr 1; ring
  rw [sigmaProd, sigmaProd, hw, thetaProd_add_one, hE]
  ring

lemma sigmaProd_add_tau {a τ : ℂ} (ha : a ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    sigmaProd a τ (z + a * τ) =
      -(exp (π * conj τ * (z / a) / τ.im + π * (τ * conj τ) / (2 * τ.im))) *
        sigmaProd a τ z := by
  have hw : (z + a * τ) / a = z / a + τ := by rw [add_div, mul_div_cancel_left₀ _ ha]
  have hy : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hc : conj τ = τ - 2 * I * τ.im := by
    apply Complex.ext <;> simp [mul_re, mul_im] <;> ring
  have hE : exp (π * (z / a + τ) ^ 2 / (2 * τ.im)) * exp (-(π * I * τ) - 2 * π * I * (z / a)) =
      exp (π * conj τ * (z / a) / τ.im + π * (τ * conj τ) / (2 * τ.im)) *
        exp (π * (z / a) ^ 2 / (2 * τ.im)) := by
    rw [← exp_add, ← exp_add, hc]
    congr 1
    field_simp <;> ring
  rw [sigmaProd, sigmaProd, hw, thetaProd_add_tau hτ]
  linear_combination
    (-(a * thetaProd τ (z / a)) / (2 * π * I * qTail (qOf τ) 1 ^ 2)) * hE

lemma sigmaProd_eq_zero_iff {a τ : ℂ} (ha : a ≠ 0) (hτ : 0 < τ.im) (z : ℂ) :
    sigmaProd a τ z = 0 ↔ ∃ m n : ℤ, z = a * (m * τ + n) := by
  have hc : 2 * π * I * qTail (qOf τ) 1 ^ 2 ≠ 0 :=
    mul_ne_zero two_pi_I_ne_zero (pow_ne_zero _ (qTail_one_ne_zero (norm_qOf_lt_one hτ)))
  rw [sigmaProd, div_eq_zero_iff, or_iff_left hc, mul_eq_zero,
    or_iff_right (mul_ne_zero ha (exp_ne_zero _)), thetaProd_eq_zero_iff hτ]
  refine exists_congr fun m ↦ exists_congr fun n ↦ ?_
  rw [div_eq_iff ha, mul_comm a]

end New

end QProduct

/-!
## The lattice, its hermitian form and Appell–Humbert data
-/

section SigmaFunction

open Complex ComplexConjugate Module PeriodPair Submodule New Set
open scoped UpperHalfPlane Real

variable (L : PeriodPair) {m : ℕ} {χ f g : ℂ → ℂ}

/-- Two entire functions `f` and `g` that agree off the translate `-t + L.lattice` of the lattice
of `L` agree everywhere. -/
lemma PeriodPair.eq_of_eq_off_lattice (t : ℂ) (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g) (h_eq : ∀ z : ℂ, z + t ∉ L.lattice → f z = g z) :
    ∀ z : ℂ, f z = g z := by
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
  have h_count : ((fun z : ℂ ↦ z + t) ⁻¹' (L.lattice : Set ℂ)).Countable :=
    (Set.to_countable (L.lattice : Set ℂ)).preimage (add_left_injective t)
  exact congrFun (hf_diff.continuous.ext_on (h_count.dense_compl ℝ) hg_diff.continuous
    fun z hz ↦ h_eq z hz)

/-- A lattice-periodic entire function is constant (Liouville). -/
lemma PeriodPair.eq_apply_zero_of_periodic (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hper : ∀ z : ℂ, ∀ l ∈ L.lattice, F (z + l) = F z) (z : ℂ) : F z = F 0 :=
  hF.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice F
    hF.continuous fun x w hw ↦ hper x w hw).isBounded z 0

/-- The area of the period parallelogram spanned by `ω₁` and `ω₂`. -/
def PeriodPair.area : ℝ := |(conj L.ω₁ * L.ω₂).im|

/-- The hermitian form (l, z) ↦ (π/A)·l̄·z on ℂ, A the area of the lattice of L, as a map
real-linear in l and complex-linear in z. -/
def PeriodPair.hermitianForm : ThetaTori.LatticeForm L.lattice :=
  (Real.pi / L.area) • (ContinuousLinearMap.mul ℂ ℂ).restrictScalars ℝ ∘L conjCLE

/-- Multiplication by a maps the lattice of L into that of M, and a·ā·area(L) = N·area(M). For a ≠ 0
this says that multiplication by a is an isogeny of degree N from L to M. -/
@[simp] def PeriodPair.IsIsogeny (M : PeriodPair) (a : ℂ) (N : ℕ) : Prop :=
  (∀ x ∈ L.lattice, a * x ∈ M.lattice) ∧ a * conj a * L.area = N * M.area

namespace New

@[simp]
lemma area_pos : 0 < L.area := by
  refine abs_pos.2 fun h ↦ ?_
  have hr : conj L.ω₁ * L.ω₂ = ((conj L.ω₁ * L.ω₂).re : ℂ) :=
    Complex.ext (by simp) (by simpa using h)
  have key := LinearIndependent.pair_iff.1 L.indep (conj L.ω₁ * L.ω₂).re (-(normSq L.ω₁)) (by
    rw [real_smul, real_smul, ← hr, ofReal_neg, ← mul_conj]
    ring)
  exact L.indep.ne_zero 0 (by simpa using normSq_eq_zero.1 (neg_eq_zero.1 key.2))

/-- Real coordinates in the periods are unique. -/
lemma periods_coords_inj {a b c d : ℝ}
    (h : (a : ℂ) * L.ω₁ + b * L.ω₂ = c * L.ω₁ + d * L.ω₂) : a = c ∧ b = d := by
  have := LinearIndependent.pair_iff.1 L.indep (a - c) (b - d) (by
    simp only [real_smul, ofReal_sub]
    linear_combination h)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

open scoped Classical in
/-- The multiplier of the sigma function: `1` on twice the lattice, `-1` elsewhere. -/
def sigmaSign (w : ℂ) : ℂ := if w / 2 ∈ L.lattice then 1 else -1

lemma sigmaSign_neg (w : ℂ) : sigmaSign L (-w) = sigmaSign L w := by
  classical
  simp [sigmaSign, neg_div]

lemma sigmaSign_mul_self (w : ℂ) : sigmaSign L w * sigmaSign L w = 1 := by
  unfold sigmaSign
  split_ifs <;> simp

@[simp] lemma hermitianForm_apply (l z : ℂ) :
    L.hermitianForm l z = Real.pi / L.area * (z * conj l) := by
  show (Real.pi / L.area : ℝ) • (conj l * z) = _
  rw [real_smul, ofReal_div, mul_comm z]

lemma two_nsmul_hermitianForm_apply (l z : ℂ) :
    (2 • L.hermitianForm) l z = 2 * L.hermitianForm l z := by
  simp only [two_nsmul, two_mul, _root_.add_apply]

/-- The Riemann form of the hermitian form (π/A)·l̄z of a period lattice of area A takes (u, v)
to Im(ūv)/A. -/
lemma riemannForm_hermitianForm (u v : ℂ) :
    L.hermitianForm.riemannForm u v = (conj u * v).im / L.area := by
  have hA := (area_pos L).ne'
  have h : (v * conj u - u * conj v).im = 2 * (conj u * v).im := by
    simp only [sub_im, mul_im, conj_re, conj_im]
    ring
  rw [riemannForm_def, hermitianForm_apply, hermitianForm_apply, ← ofReal_div, ← mul_sub,
    im_ofReal_mul, h, div_mul_eq_mul_div, div_div,
    div_eq_div_iff (mul_ne_zero hA Real.two_pi_pos.ne') hA]
  ring

/-- For some `k = ±1` the Riemann form of `L.hermitianForm` takes the value `k` at the two
periods. -/
lemma exists_riemannForm_periods_eq_sign :
    ∃ k ∈ ([1, -1] : List ℤ), L.hermitianForm.riemannForm L.ω₁ L.ω₂ = k := by
  have hA := area_pos L
  rcases le_total 0 (conj L.ω₁ * L.ω₂).im with h | h
  · refine ⟨1, by simp, ?_⟩
    have e : (conj L.ω₁ * L.ω₂).im = L.area := (abs_of_nonneg h).symm
    rw [riemannForm_hermitianForm, e, div_self hA.ne', Int.cast_one]
  · refine ⟨-1, by simp, ?_⟩
    have e : (conj L.ω₁ * L.ω₂).im = -L.area := by rw [area, abs_of_nonpos h, neg_neg]
    rw [riemannForm_hermitianForm, e, neg_div, div_self hA.ne', Int.cast_neg, Int.cast_one]

lemma half_mem_lattice_iff_even (m n : ℤ) :
    (m * L.ω₁ + n * L.ω₂) / 2 ∈ L.lattice ↔ Even m ∧ Even n := by
  rw [mem_lattice]
  constructor
  · rintro ⟨a, b, h⟩
    have := periods_coords_inj L (a := m) (b := n) (c := 2 * a) (d := 2 * b) (by
      push_cast
      linear_combination -2 * h)
    refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
    · have h1 : m = 2 * a := by exact_mod_cast this.1
      omega
    · have h2 : n = 2 * b := by exact_mod_cast this.2
      omega
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a, b, by push_cast; ring⟩

/-- `sigmaSign` in coordinates: `(-1)^{mn + m + n}`. -/
lemma sigmaSign_combo (m n : ℤ) :
    sigmaSign L (m * L.ω₁ + n * L.ω₂) = (-1 : ℂ) ^ (m * n + m + n) := by
  have h : Even (m * n + m + n) ↔ Even m ∧ Even n := by
    simp only [Int.even_add, Int.even_mul]
    tauto
  unfold sigmaSign
  rw [neg_one_zpow_eq_ite]
  simp only [half_mem_lattice_iff_even, h]

variable {L}

open scoped Classical in
/-- The form H(l, z) = (π/A)·l̄·z and the multiplier `New.sigmaSign` are Appell–Humbert data
for the lattice. -/
instance isAppellHumbert_hermitianForm : IsAppellHumbert L.hermitianForm (sigmaSign L) where
  re_symm u v := by
    simp only [hermitianForm_apply, ← ofReal_div, re_ofReal_mul, mul_re, conj_re, conj_im]
    ring
  norm_eq_one l _ := by
    unfold sigmaSign
    split_ifs <;> simp
  semicharacter l hl m hm := by
    obtain ⟨a, b, rfl⟩ := mem_lattice.1 hl
    obtain ⟨c, d, rfl⟩ := mem_lattice.1 hm
    obtain ⟨k, hk, h_riem⟩ := exists_riemannForm_periods_eq_sign L
    have h_det : L.hermitianForm.riemannForm (c * L.ω₁ + d * L.ω₂) (a * L.ω₁ + b * L.ω₂) =
        (((c * b - d * a) * k : ℤ) : ℝ) := by
      rw [Int.cast_mul, ← h_riem]
      simp only [riemannForm_hermitianForm, div_eq_mul_inv]
      have : (conj (c * L.ω₁ + d * L.ω₂) * (a * L.ω₁ + b * L.ω₂)).im =
          ((c * b - d * a : ℤ) : ℝ) * (conj L.ω₁ * L.ω₂).im := by
        simp only [map_add, map_mul, map_intCast, mul_im, mul_re, add_re, add_im, conj_re,
          conj_im, intCast_re, intCast_im, Int.cast_sub, Int.cast_mul]
        ring
      rw [this]
      ring
    have h_sum : (a : ℂ) * L.ω₁ + b * L.ω₂ + (c * L.ω₁ + d * L.ω₂) =
        ((a + c : ℤ) : ℂ) * L.ω₁ + ((b + d : ℤ) : ℂ) * L.ω₂ := by push_cast; ring
    have hexp : exp (π * I * (((c * b - d * a) * k : ℤ) : ℂ)) =
        (-1 : ℂ) ^ ((c * b - d * a) * k) := by
      rw [mul_comm, exp_int_mul, exp_pi_mul_I]
    obtain ⟨t, ht⟩ : ∃ t : ℤ, (a + c) * (b + d) + (a + c) + (b + d) =
        (a * b + a + b) + (c * d + c + d) + (c * b - d * a) * k + 2 * t := by
      fin_cases hk
      · exact ⟨a * d, by ring⟩
      · exact ⟨c * b, by ring⟩
    have h1 : (-1 : ℂ) ≠ 0 := by norm_num
    have hcast : ((((c * b - d * a) * k : ℤ) : ℝ) : ℂ) = (((c * b - d * a) * k : ℤ) : ℂ) :=
      ofReal_intCast _
    rw [h_det, hcast, hexp, h_sum, sigmaSign_combo, sigmaSign_combo, sigmaSign_combo, ht,
      zpow_add₀ h1, zpow_add₀ h1, zpow_add₀ h1, (even_two_mul t).neg_one_zpow, mul_one]

/-- If multiplication by the complex number a maps the lattice of L into the lattice of M, then
a·ā·area(L) = N·area(M) for some natural number N. -/
lemma exists_isIsogeny_of_mul_mem_lattice {M : PeriodPair} {a : ℂ}
    (ha : ∀ x ∈ L.lattice, a * x ∈ M.lattice) : ∃ N : ℕ, L.IsIsogeny M a N := by
  -- the integer matrix of multiplication by `a`; the area is multiplied by its determinant
  obtain ⟨p, q, h1⟩ := mem_lattice.1 (ha _ L.ω₁_mem_lattice)
  obtain ⟨r, s, h2⟩ := mem_lattice.1 (ha _ L.ω₂_mem_lattice)
  have e1 : (conj (a * L.ω₁) * (a * L.ω₂)).im = normSq a * (conj L.ω₁ * L.ω₂).im := by
    rw [map_mul, mul_mul_mul_comm, ← normSq_eq_conj_mul_self, im_ofReal_mul]
  have e2 : (conj (a * L.ω₁) * (a * L.ω₂)).im =
      ((p * s - q * r : ℤ) : ℝ) * (conj M.ω₁ * M.ω₂).im := by
    rw [← h1, ← h2]
    simp only [map_add, map_mul, map_intCast, mul_im, mul_re, add_re, add_im, conj_re,
      conj_im, intCast_re, intCast_im, Int.cast_sub, Int.cast_mul]
    ring
  have key : normSq a * L.area = ((p * s - q * r).natAbs : ℝ) * M.area := by
    have := congrArg (fun x : ℝ ↦ |x|) (e1.symm.trans e2)
    simp only [abs_mul, abs_of_nonneg (normSq_nonneg a)] at this
    rw [area, area, this, Nat.cast_natAbs, Int.cast_abs]
  refine ⟨(p * s - q * r).natAbs, ha, ?_⟩
  rw [mul_conj]
  exact_mod_cast key

/-- The Riemann form `E` of `L.hermitianForm` is positive: `E(u, iu) > 0` for every `u ≠ 0`. -/
instance : IsPosRiemann L.hermitianForm := by
  refine ⟨fun u hu ↦ ?_⟩
  have h : (conj u * (I * u)).im = normSq u := by
    simp only [mul_im, mul_re, conj_re, conj_im, I_re, I_im, normSq_apply]
    ring
  rw [riemannForm_hermitianForm, smul_eq_mul, h]
  exact div_pos (normSq_pos.2 hu) (area_pos L)

/-- Expansion of `w` in the periods through the Riemann form `E` of `L.hermitianForm`:
`E(ω₁, ω₂) w = E(w, ω₂) ω₁ - E(w, ω₁) ω₂`. -/
lemma riemannForm_periods_mul_eq_sub (L : PeriodPair) (w : ℂ) :
    (L.hermitianForm.riemannForm L.ω₁ L.ω₂ : ℂ) * w =
      L.hermitianForm.riemannForm w L.ω₂ * L.ω₁ - L.hermitianForm.riemannForm w L.ω₁ * L.ω₂ := by
  obtain ⟨α, β, rfl⟩ : ∃ α β : ℝ, w = α • L.ω₁ + β • L.ω₂ :=
    ⟨L.basis.repr w 0, L.basis.repr w 1, by
      conv_lhs => rw [← L.basis.sum_repr w]
      simp [Fin.sum_univ_two]⟩
  have hs : L.hermitianForm.riemannForm L.ω₂ L.ω₁ =
      -L.hermitianForm.riemannForm L.ω₁ L.ω₂ := riemannForm_swap _ _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, riemannForm_self, hs,
    smul_eq_mul, mul_zero, add_zero, zero_add, real_smul]
  push_cast
  ring

/-- The dual lattice of `L.hermitianForm` is the lattice itself. -/
lemma mem_dualLattice_hermitianForm_iff (v : ℂ) :
    v ∈ L.hermitianForm.dualLattice ↔ v ∈ L.lattice := by
  have le : L.lattice ≤ L.hermitianForm.dualLattice :=
    IsAppellHumbert.le_dualLattice (χ := sigmaSign L)
  refine ⟨fun hv ↦ ?_, fun hv ↦ le hv⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, L.hermitianForm.riemannForm v L.ω₁ = a := hv _ L.ω₁_mem_lattice
  obtain ⟨b, hb⟩ : ∃ b : ℤ, L.hermitianForm.riemannForm v L.ω₂ = b := hv _ L.ω₂_mem_lattice
  obtain ⟨k, hk, h_riem⟩ := exists_riemannForm_periods_eq_sign L
  have h := riemannForm_periods_mul_eq_sub L v
  rw [h_riem, ha, hb] at h
  push_cast at h
  have hk2 : (k : ℂ) * k = 1 := by fin_cases hk <;> simp
  refine mem_lattice.2 ⟨k * b, -(k * a), ?_⟩
  push_cast
  linear_combination (-(k : ℂ)) * h + v * hk2

/-- `v` is in the dual lattice of `m H` iff `m v` is in the lattice. -/
lemma mem_dualLattice_nsmul_iff (L : PeriodPair) (m : ℕ) (v : ℂ) :
    v ∈ (m • L.hermitianForm).dualLattice ↔ (m : ℂ) * v ∈ L.lattice := by
  rw [ThetaTori.mem_dualLattice_nsmul, mem_dualLattice_hermitianForm_iff, nsmul_eq_mul]

/-- Let `Λ` be the lattice of the period pair `L`, with covolume `A`, and let `H = L.hermitianForm`
be the hermitian form `(l, z) ↦ (π / A) · l̄ · z`. For `m ≠ 0`, `Λ` is `m` times the dual lattice of
`m H`, that is, of the points `v` at which the Riemann form of `m H` is integral against every
`l ∈ Λ`. Both sides are read as subgroups of that dual lattice. -/
lemma addSubgroupOf_dualLattice_nsmul_eq_range (L : PeriodPair) (m : ℕ) [NeZero m] :
    L.lattice.toAddSubgroup.addSubgroupOf (m • L.hermitianForm).dualLattice.toAddSubgroup =
      (nsmulAddMonoidHom m :
        (m • L.hermitianForm).dualLattice →+ (m • L.hermitianForm).dualLattice).range := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  ext x
  rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
  constructor
  · intro hx
    have hy : (x : ℂ) / m ∈ (m • L.hermitianForm).dualLattice := by
      rw [mem_dualLattice_nsmul_iff, mul_div_cancel₀ _ hm]
      exact hx
    refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
    simp [nsmul_eq_mul, mul_div_cancel₀ _ hm]
  · rintro ⟨y, rfl⟩
    have := (mem_dualLattice_nsmul_iff L m y).1 y.2
    simpa [nsmul_eq_mul] using this

/-- For Appell–Humbert data `(H, χ)` with `H = L.hermitianForm` and `m ≠ 0`, the theta functions
for `(m H, χ ^ m)` form a space of dimension `m`. -/
lemma IsAppellHumbert.finrank_thetaSpace_nsmul [h : IsAppellHumbert L.hermitianForm χ] [NeZero m] :
    finrank ℂ ((m • L.hermitianForm).thetaSpace (χ ^ m)) = m := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have mem : ∀ x : (m • L.hermitianForm).dualLattice, (m : ℂ) * x ∈ L.lattice :=
    fun x ↦ (mem_dualLattice_nsmul_iff L m _).1 x.2
  -- `dual / lattice ≅ (ℤ/m)²` through the coordinates of `m x`
  let φ : (m • L.hermitianForm).dualLattice →+ ZMod m × ZMod m :=
    AddMonoidHom.mk' (fun x ↦
      (((L.latticeEquivProd ⟨_, mem x⟩).1 : ZMod m), ((L.latticeEquivProd ⟨_, mem x⟩).2 : ZMod m)))
      (fun x y ↦ by
        dsimp only
        have : (⟨_, mem (x + y)⟩ : L.lattice) = ⟨_, mem x⟩ + ⟨_, mem y⟩ :=
          Subtype.ext (by simp [mul_add])
        rw [this, map_add]
        simp)
  have surj : Function.Surjective φ := by
    rintro ⟨r, s⟩
    set p : L.lattice := L.latticeEquivProd.symm ((r.val : ℤ), (s.val : ℤ)) with hp
    have hx : (p : ℂ) / m ∈ (m • L.hermitianForm).dualLattice := by
      rw [mem_dualLattice_nsmul_iff, mul_div_cancel₀ _ hm]
      exact p.2
    refine ⟨⟨_, hx⟩, ?_⟩
    have : (⟨_, mem ⟨_, hx⟩⟩ : L.lattice) = p := Subtype.ext (mul_div_cancel₀ _ hm)
    show (((L.latticeEquivProd ⟨_, mem ⟨_, hx⟩⟩).1 : ZMod m),
      ((L.latticeEquivProd ⟨_, mem ⟨_, hx⟩⟩).2 : ZMod m)) = (r, s)
    rw [this, hp, LinearEquiv.apply_symm_apply]
    simp
  have ker : φ.ker =
      L.lattice.toAddSubgroup.addSubgroupOf (m • L.hermitianForm).dualLattice.toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    set p := L.latticeEquivProd ⟨_, mem x⟩ with hp
    have hx : (m : ℂ) * x = p.1 * L.ω₁ + p.2 * L.ω₂ := by
      rw [← latticeEquiv_symm_apply, hp, LinearEquiv.symm_apply_apply]
    have hφ : φ x = ((p.1 : ZMod m), (p.2 : ZMod m)) := rfl
    rw [hφ, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine mem_lattice.2 ⟨a, b, mul_left_cancel₀ hm ?_⟩
      rw [hx, ha, hb]
      push_cast
      ring
    · intro h'
      have : (⟨_, mem x⟩ : L.lattice) = (m : ℤ) • ⟨(x : ℂ), h'⟩ :=
        Subtype.ext (by simp [zsmul_eq_mul])
      simp only [hp, this, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      exact ⟨dvd_mul_right _ _, dvd_mul_right _ _⟩
  have index : L.lattice.toAddSubgroup.relIndex
      (m • L.hermitianForm).dualLattice.toAddSubgroup = m ^ 2 := by
    rw [AddSubgroup.relIndex, ← ker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 surj,
      AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod, sq]
  have key := IsAppellHumbert.finrank_thetaSpace_sq (L := L.lattice)
    (B := m • L.hermitianForm) (χ := χ ^ m)
  exact Nat.pow_left_injective two_ne_zero (key.trans index)

/-- Two Appell–Humbert multipliers for `L.hermitianForm` that agree at the periods agree on the
lattice. -/
lemma IsAppellHumbert.multiplier_eq_of_periods {ψ : ℂ → ℂ}
    [IsAppellHumbert L.hermitianForm χ] [IsAppellHumbert L.hermitianForm ψ]
    (h1 : χ L.ω₁ = ψ L.ω₁) (h2 : χ L.ω₂ = ψ L.ω₂) : ∀ l ∈ L.lattice, χ l = ψ l := by
  have zero (φ : ℂ → ℂ) [h : IsAppellHumbert L.hermitianForm φ] : φ 0 = 1 := by
    have e := IsAppellHumbert.semicharacter (L := L.lattice) (B := L.hermitianForm) (χ := φ)
      0 (zero_mem _) 0 (zero_mem _)
    have ne : φ 0 ≠ 0 :=
      IsAppellHumbert.ne_zero (L := L.lattice) (B := L.hermitianForm) (zero_mem _)
    simp only [add_zero, map_zero, LinearMap.zero_apply, ofReal_zero, mul_zero, exp_zero,
      mul_one] at e
    exact mul_left_cancel₀ ne (by rw [mul_one]; exact e.symm)
  have neg (φ : ℂ → ℂ) [h : IsAppellHumbert L.hermitianForm φ] (l : ℂ) (hl : l ∈ L.lattice) :
      φ (-l) = (φ l)⁻¹ := by
    have e := IsAppellHumbert.semicharacter (L := L.lattice) (B := L.hermitianForm) (χ := φ)
      l hl (-l) (neg_mem hl)
    simp only [add_neg_cancel, map_neg, LinearMap.neg_apply, riemannForm_self, neg_zero,
      ofReal_zero, mul_zero, exp_zero, mul_one, zero φ] at e
    exact eq_inv_of_mul_eq_one_right e.symm
  let S : AddSubgroup ℂ :=
    { carrier := {l | l ∈ L.lattice ∧ χ l = ψ l}
      zero_mem' := ⟨zero_mem _, by rw [zero χ, zero ψ]⟩
      add_mem' := fun {x y} hx hy ↦ ⟨add_mem hx.1 hy.1, by
        rw [IsAppellHumbert.semicharacter (L := L.lattice) (B := L.hermitianForm) (χ := χ)
            x hx.1 y hy.1,
          IsAppellHumbert.semicharacter (L := L.lattice) (B := L.hermitianForm) (χ := ψ)
            x hx.1 y hy.1, hx.2, hy.2]⟩
      neg_mem' := fun {x} hx ↦ ⟨neg_mem hx.1, by rw [neg χ x hx.1, neg ψ x hx.1, hx.2]⟩ }
  intro l hl
  obtain ⟨a, b, rfl⟩ := mem_lattice.1 hl
  have m1 : L.ω₁ ∈ S := ⟨L.ω₁_mem_lattice, h1⟩
  have m2 : L.ω₂ ∈ S := ⟨L.ω₂_mem_lattice, h2⟩
  have := add_mem (zsmul_mem m1 a) (zsmul_mem m2 b)
  simp only [zsmul_eq_mul] at this
  exact this.2

/-! ### The function `℘ f²` -/

open scoped Classical in
/-- The function `℘ f²` for the lattice of `L`, given the value `f′²` at the lattice points,
where `℘` has its poles. -/
def _root_.PeriodPair.weierstrassPMulSq (L : PeriodPair) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then deriv f z ^ 2 else ℘[L] z * f z ^ 2

lemma _root_.PeriodPair.weierstrassPMulSq_of_mem {z : ℂ} (hz : z ∈ L.lattice) :
    L.weierstrassPMulSq f z = deriv f z ^ 2 :=
  by classical exact if_pos hz

/-- Off the lattice the value of `℘ f²` is the product of `℘` and `f²`. -/
lemma _root_.PeriodPair.weierstrassPMulSq_of_notMem {z : ℂ} (hz : z ∉ L.lattice) :
    L.weierstrassPMulSq f z = ℘[L] z * f z ^ 2 :=
  by classical exact if_neg hz

lemma _root_.PeriodPair.weierstrassPMulSq_smul (c : ℂ) (f : ℂ → ℂ) :
    L.weierstrassPMulSq (c • f) = c ^ 2 • L.weierstrassPMulSq f := by
  funext z
  have hd : deriv (c • f) z = c * deriv f z := by
    show deriv (fun y ↦ c * f y) z = _
    rw [deriv_const_mul_field]
  by_cases hz : z ∈ L.lattice
  · simp only [Pi.smul_apply, smul_eq_mul, weierstrassPMulSq_of_mem hz, hd]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, weierstrassPMulSq_of_notMem hz]
    ring

/-- For an entire function `f` vanishing at every point of the period lattice of `L`, the function
`L.weierstrassPMulSq f` is entire. -/
lemma differentiable_weierstrassPMulSq (f_diff : Differentiable ℂ f)
    (f_lattice : ∀ l ∈ L.lattice, f l = 0) :
    Differentiable ℂ (L.weierstrassPMulSq f) := by
  have off (w : ℂ) (hw : w ∉ L.lattice) : DifferentiableAt ℂ (L.weierstrassPMulSq f) w := by
    have hp : AnalyticAt ℂ ℘[L] w := L.analyticOnNhd_weierstrassP w hw
    refine (hp.differentiableAt.mul ((f_diff w).pow 2)).congr_of_eventuallyEq ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hw] with x hx
    exact weierstrassPMulSq_of_notMem hx
  intro l
  by_cases hl : l ∈ L.lattice
  swap
  · exact off l hl
  have punct : ∀ᶠ w in nhdsWithin l {l}ᶜ, w ∉ L.lattice := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds l),
      self_mem_nhdsWithin] with w hw hne hmem
    exact hw ⟨hmem, hne⟩
  -- remove the singularity: `℘ f² = ((w - l)² ℘ w) (f w / (w - l))²`
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (punct.mono off) (continuousWithinAt_compl_self.1 ?_)).differentiableAt
  show Filter.Tendsto (L.weierstrassPMulSq f) (nhdsWithin l {l}ᶜ)
    (nhds (L.weierstrassPMulSq f l))
  have hexc : ContinuousAt ℘[L - l] l := (L.analyticAt_weierstrassPExcept l).continuousAt
  have hP : ContinuousAt (fun w : ℂ ↦ (w - l) ^ 2 * (℘[L - l] w - 1 / l ^ 2) + 1) l :=
    (((continuousAt_id.sub continuousAt_const).pow 2).mul
      (hexc.sub continuousAt_const)).add continuousAt_const
  have hslope := hasDerivAt_iff_tendsto_slope.1 (f_diff l).hasDerivAt
  have h := (hP.tendsto.mono_left (nhdsWithin_le_nhds (s := {l}ᶜ))).mul (hslope.pow 2)
  have val : ((l - l) ^ 2 * (℘[L - l] l - 1 / l ^ 2) + 1) * deriv f l ^ 2 =
      L.weierstrassPMulSq f l := by
    rw [weierstrassPMulSq_of_mem hl]
    ring
  rw [val] at h
  refine h.congr' ?_
  filter_upwards [punct, self_mem_nhdsWithin] with w hw hne
  have hwl : w - l ≠ 0 := sub_ne_zero.2 hne
  simp only [slope_def_field, f_lattice l hl, sub_zero]
  rw [weierstrassPMulSq_of_notMem hw, ← L.weierstrassPExcept_add ⟨l, hl⟩ w]
  field_simp <;> ring

/-- A theta function that vanishes at `0` vanishes on the lattice. -/
lemma theta_eq_zero_of_mem_lattice (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_zero : f 0 = 0)
    {l : ℂ} (hl : l ∈ L.lattice) : f l = 0 := by
  have := hf.2 l hl 0
  rwa [zero_add, hf_zero, mul_zero] at this

/-- The factor of automorphy of `2H` is the square of that of `H`. -/
lemma exp_two_hermitianForm (l z : ℂ) :
    exp ((2 • L.hermitianForm) l z + (2 • L.hermitianForm) l l / 2) =
      exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 := by
  rw [two_nsmul_hermitianForm_apply, two_nsmul_hermitianForm_apply, sq, ← exp_add]
  congr 1
  ring

/-- At a zero, the derivative obeys the same quasi-period rule as the function. -/
lemma deriv_add_of_rule {F : ℂ → ℂ} (hF : Differentiable ℂ F) {k l z : ℂ}
    (h : ∀ w : ℂ, F (w + l) = k * exp (L.hermitianForm l w + L.hermitianForm l l / 2) * F w)
    (hz : F z = 0) :
    deriv F (z + l) = k * exp (L.hermitianForm l z + L.hermitianForm l l / 2) * deriv F z := by
  have he : DifferentiableAt ℂ
      (fun w : ℂ ↦ k * exp (L.hermitianForm l w + L.hermitianForm l l / 2)) z :=
    (((L.hermitianForm l).differentiableAt.add_const _).cexp).const_mul k
  rw [← deriv_comp_add_const, funext h, deriv_fun_mul he (hF z), hz, mul_zero, zero_add]

/-- Enough to check the quasi-period rule of `sigmaSign` on two generators of the lattice. -/
lemma mem_thetaSpace_sigmaSign_of_generators {F : ℂ → ℂ} (hF : Differentiable ℂ F) {g1 g2 : ℂ}
    (gen : ∀ l ∈ L.lattice, ∃ p n : ℤ, l = p • g1 + n • g2) (m1 : g1 ∈ L.lattice)
    (m2 : g2 ∈ L.lattice)
    (r1 : ∀ z : ℂ, F (z + g1) = sigmaSign L g1 *
      exp (L.hermitianForm g1 z + L.hermitianForm g1 g1 / 2) * F z)
    (r2 : ∀ z : ℂ, F (z + g2) = sigmaSign L g2 *
      exp (L.hermitianForm g2 z + L.hermitianForm g2 g2 / 2) * F z) :
    F ∈ L.hermitianForm.thetaSpace (sigmaSign L) := by
  let S : AddSubgroup ℂ :=
    { carrier := {l | l ∈ L.lattice ∧ ∀ z : ℂ, F (z + l) =
        sigmaSign L l * exp (L.hermitianForm l z + L.hermitianForm l l / 2) * F z}
      zero_mem' := ⟨zero_mem _, fun z ↦ by simp [sigmaSign]⟩
      add_mem' := by
        rintro l m ⟨hl, h1⟩ ⟨hm, h2⟩
        refine ⟨add_mem hl hm, fun z ↦ ?_⟩
        have le : L.lattice ≤ L.hermitianForm.dualLattice :=
          IsAppellHumbert.le_dualLattice (χ := sigmaSign L)
        obtain ⟨n, hn⟩ : ∃ n : ℤ, L.hermitianForm.riemannForm l m = n := le hl m hm
        have hsub := IsAppellHumbert.sub_eq_riemannForm (L := L.lattice)
          (B := L.hermitianForm) (χ := sigmaSign L) l m
        have hph : exp (π * I * L.hermitianForm.riemannForm m l) =
            exp ((L.hermitianForm l m - L.hermitianForm m l) / 2) := by
          rw [exp_eq_exp_iff_exists_int]
          refine ⟨-n, ?_⟩
          rw [hsub, riemannForm_swap l m, hn]
          push_cast
          ring
        have hexp : exp (L.hermitianForm l (z + m) + L.hermitianForm l l / 2) *
              exp (L.hermitianForm m z + L.hermitianForm m m / 2) =
            exp ((L.hermitianForm l m - L.hermitianForm m l) / 2) *
              exp (L.hermitianForm (l + m) z + L.hermitianForm (l + m) (l + m) / 2) := by
          rw [← exp_add, ← exp_add]
          congr 1
          simp only [map_add, _root_.add_apply]
          ring
        rw [show z + (l + m) = z + m + l by ring, h1, h2,
          IsAppellHumbert.semicharacter (L := L.lattice) (B := L.hermitianForm)
            (χ := sigmaSign L) l hl m hm, hph]
        linear_combination (sigmaSign L l * sigmaSign L m * F z) * hexp
      neg_mem' := by
        rintro l ⟨hl, h1⟩
        refine ⟨neg_mem hl, fun z ↦ ?_⟩
        have h := h1 (z - l)
        rw [sub_add_cancel] at h
        have hexp : exp (L.hermitianForm (-l) z + L.hermitianForm (-l) (-l) / 2) *
            exp (L.hermitianForm l (z - l) + L.hermitianForm l l / 2) = 1 := by
          rw [← exp_add, ← exp_zero]
          congr 1
          simp only [map_neg, _root_.neg_apply, map_sub, neg_neg]
          ring
        rw [← sub_eq_add_neg, sigmaSign_neg, h]
        linear_combination
          (-(F (z - l) * (sigmaSign L l * sigmaSign L l))) * hexp
            - F (z - l) * sigmaSign_mul_self L l }
  refine ⟨hF, fun l hl z ↦ ?_⟩
  obtain ⟨p, n, rfl⟩ := gen l hl
  have h1 : g1 ∈ S := ⟨m1, r1⟩
  have h2 : g2 ∈ S := ⟨m2, r2⟩
  exact (add_mem (zsmul_mem h1 p) (zsmul_mem h2 n) : p • g1 + n • g2 ∈ S).2 z

/-! ### Periods in normal form -/

/-- The area of the period parallelogram is |ω₂|²·|Im(ω₁/ω₂)|. -/
lemma area_eq_norm_sq_mul_abs_im (L : PeriodPair) :
    L.area = ‖L.ω₂‖ ^ 2 * |(L.ω₁ * L.ω₂⁻¹).im| := by
  have h2 : L.ω₂ ≠ 0 := L.indep.ne_zero 1
  have h : conj L.ω₁ * L.ω₂ = conj (L.ω₁ * L.ω₂⁻¹) * (normSq L.ω₂ : ℂ) := by
    rw [← mul_conj, map_mul, map_inv₀, mul_assoc, mul_left_comm (conj L.ω₂)⁻¹,
      inv_mul_cancel₀ ((map_ne_zero _).2 h2), mul_one]
  rw [area, h, im_mul_ofReal, conj_im, neg_mul, abs_neg, abs_mul,
    abs_of_nonneg (normSq_nonneg _), normSq_eq_norm_sq, mul_comm]

/-- Every period lattice is a(ℤτ + ℤ) with a ≠ 0 and τ in the upper half plane: e enumerates it by
(m, n) ↦ a(mτ + n). The area of its period parallelogram (`PeriodPair.area`) is then |a|² Im τ. -/
lemma exists_lattice_eq_mul_tau (L : PeriodPair) :
    ∃ (a : ℂ) (τ : ℍ) (e : ℤ × ℤ ≃ L.lattice),
      (∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) ∧
      a ≠ 0 ∧
      L.area = ‖a‖ ^ 2 * τ.im := by
  have h2 : L.ω₂ ≠ 0 := L.indep.ne_zero 1
  have hr : (L.ω₁ * L.ω₂⁻¹).im ≠ 0 := fun h ↦
    (area_pos L).ne' (by rw [area_eq_norm_sq_mul_abs_im, h, abs_zero, mul_zero])
  have harea := area_eq_norm_sq_mul_abs_im L
  rcases lt_or_gt_of_ne hr with h | h
  · have hτ : 0 < (-(L.ω₁ * L.ω₂⁻¹)).im := by rw [neg_im]; exact neg_pos.2 h
    refine ⟨L.ω₂, ⟨_, hτ⟩,
      ((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)).trans L.latticeEquivProd.symm.toEquiv,
      fun p ↦ ?_, h2, ?_⟩
    · show (L.latticeEquivProd.symm (-p.1, p.2) : ℂ) =
        L.ω₂ * (p.1 * -(L.ω₁ * L.ω₂⁻¹) + p.2)
      rw [latticeEquiv_symm_apply]
      push_cast
      field_simp
    · show L.area = ‖L.ω₂‖ ^ 2 * (-(L.ω₁ * L.ω₂⁻¹)).im
      rw [harea, abs_of_neg h, neg_im]
  · refine ⟨L.ω₂, ⟨_, h⟩, L.latticeEquivProd.symm.toEquiv, fun p ↦ ?_, h2, ?_⟩
    · show (L.latticeEquivProd.symm p : ℂ) = L.ω₂ * (p.1 * (L.ω₁ * L.ω₂⁻¹) + p.2)
      rw [latticeEquiv_symm_apply]
      field_simp
    · show L.area = ‖L.ω₂‖ ^ 2 * (L.ω₁ * L.ω₂⁻¹).im
      rw [harea, abs_of_pos h]

/-! ### The sigma function -/

/-- The scale `a` in `lattice = a (ℤτ + ℤ)`. -/
def _root_.PeriodPair.sigmaScale (L : PeriodPair) : ℂ := (exists_lattice_eq_mul_tau L).choose

/-- The period ratio `τ` in `lattice = a (ℤτ + ℤ)`. -/
def _root_.PeriodPair.sigmaTau (L : PeriodPair) : ℍ :=
  (exists_lattice_eq_mul_tau L).choose_spec.choose

/-- The sigma function of `L`: the explicit q-product `New.sigmaProd`. It is the odd theta function
for `L.hermitianForm` and the multiplier `sigmaSign L` with derivative `1` at `0`. -/
def _root_.PeriodPair.σ (L : PeriodPair) : ℂ → ℂ := sigmaProd L.sigmaScale L.sigmaTau

lemma sigmaScale_spec (L : PeriodPair) : L.sigmaScale ≠ 0 ∧
    L.area = ‖L.sigmaScale‖ ^ 2 * (L.sigmaTau : ℂ).im ∧
    ∀ z : ℂ, z ∈ L.lattice ↔ ∃ p n : ℤ, z = L.sigmaScale * (p * L.sigmaTau + n) := by
  obtain ⟨e, he, ha, harea⟩ := (exists_lattice_eq_mul_tau L).choose_spec.choose_spec
  refine ⟨ha, harea, fun z ↦ ⟨fun hz ↦ ?_, ?_⟩⟩
  · refine ⟨(e.symm ⟨z, hz⟩).1, (e.symm ⟨z, hz⟩).2, ?_⟩
    have := he (e.symm ⟨z, hz⟩)
    rwa [e.apply_symm_apply] at this
  · rintro ⟨p, n, rfl⟩
    have := (e (p, n)).2
    rwa [he (p, n)] at this

@[fun_prop]
lemma differentiable_sigma : Differentiable ℂ L.σ :=
  differentiable_sigmaProd _ L.sigmaTau.im_pos

@[simp]
lemma sigma_neg (z : ℂ) : L.σ (-z) = -L.σ z := sigmaProd_neg _ _ z

@[simp] lemma sigma_apply_zero : L.σ 0 = 0 :=
  Function.Odd.map_zero sigma_neg

@[simp] lemma deriv_sigma_zero : deriv L.σ 0 = 1 :=
  (hasDerivAt_sigmaProd_zero (sigmaScale_spec L).1 L.sigmaTau.im_pos).deriv

lemma _root_.PeriodPair.sigma_ne_zero : L.σ ≠ 0 :=
  fun h_zero ↦ by
    have := deriv_sigma_zero (L := L)
    rw [h_zero] at this
    simp at this

/-- The sigma function `L.σ` of `L` vanishes at `z` if and only if `z` lies in the period lattice of
`L`. -/
@[simp] lemma sigma_eq_zero_iff {z : ℂ} : L.σ z = 0 ↔ z ∈ L.lattice := by
  obtain ⟨ha, -, hmem⟩ := sigmaScale_spec L
  rw [hmem]
  exact sigmaProd_eq_zero_iff ha L.sigmaTau.im_pos z

lemma sigma_mem_thetaSpace : L.σ ∈ L.hermitianForm.thetaSpace (sigmaSign L) := by
  obtain ⟨ha, harea, hmem⟩ := sigmaScale_spec L
  set a : ℂ := L.sigmaScale with haa
  set τ : ℂ := (L.sigmaTau : ℂ) with hτdef
  have hτ : 0 < τ.im := L.sigmaTau.im_pos
  have hy : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hca : conj a ≠ 0 := (map_ne_zero _).2 ha
  have hA : (L.area : ℂ) = a * conj a * τ.im := by
    rw [harea, ofReal_mul, ofReal_pow, mul_conj']
  have m1 : a ∈ L.lattice := (hmem a).2 ⟨0, 1, by simp⟩
  have m2 : a * τ ∈ L.lattice := (hmem _).2 ⟨1, 0, by simp⟩
  have half1 : a / 2 ∉ L.lattice := by
    rw [hmem]
    rintro ⟨p, n, h⟩
    have h' : (p : ℂ) * τ + n = 1 / 2 :=
      mul_left_cancel₀ ha (by linear_combination -h)
    have him := congrArg Complex.im h'
    have hre := congrArg Complex.re h'
    have hp : p = 0 := by
      have : (p : ℝ) * τ.im = 0 := by simpa [mul_im] using him
      exact_mod_cast (mul_eq_zero.1 this).resolve_right hτ.ne'
    subst hp
    have : (n : ℝ) = 1 / 2 := by simpa using hre
    have h2 : (2 * n : ℤ) = 1 := by
      have : (2 * (n : ℝ)) = 1 := by linarith
      exact_mod_cast this
    omega
  have half2 : a * τ / 2 ∉ L.lattice := by
    rw [hmem]
    rintro ⟨p, n, h⟩
    have h' : (p : ℂ) * τ + n = τ / 2 :=
      mul_left_cancel₀ ha (by linear_combination -h)
    have him := congrArg Complex.im h'
    have : (p : ℝ) * τ.im = τ.im / 2 := by simpa [mul_im] using him
    have hp : (p : ℝ) = 1 / 2 := mul_right_cancel₀ hτ.ne' (by linear_combination this)
    have h2 : (2 * p : ℤ) = 1 := by
      have : (2 * (p : ℝ)) = 1 := by linarith
      exact_mod_cast this
    omega
  have e1 : sigmaSign L a = -1 := by
    classical exact if_neg half1
  have e2 : sigmaSign L (a * τ) = -1 := by
    classical exact if_neg half2
  refine mem_thetaSpace_sigmaSign_of_generators differentiable_sigma (g1 := a * τ) (g2 := a)
    (fun l hl ↦ ?_) m2 m1 (fun z ↦ ?_) (fun z ↦ ?_)
  · obtain ⟨p, n, h⟩ := (hmem l).1 hl
    exact ⟨p, n, by rw [h, zsmul_eq_mul, zsmul_eq_mul]; ring⟩
  · have key := sigmaProd_add_tau ha hτ z
    have hexp : L.hermitianForm (a * τ) z + L.hermitianForm (a * τ) (a * τ) / 2 =
        π * conj τ * (z / a) / τ.im + π * (τ * conj τ) / (2 * τ.im) := by
      rw [hermitianForm_apply, hermitianForm_apply, hA, map_mul]
      field_simp <;> ring
    rw [e2, hexp, neg_one_mul]
    exact key
  · have key := sigmaProd_add_one ha τ z
    have hexp : L.hermitianForm a z + L.hermitianForm a a / 2 =
        π * (z / a) / τ.im + π / (2 * τ.im) := by
      rw [hermitianForm_apply, hermitianForm_apply, hA]
      field_simp <;> ring
    rw [e1, hexp, neg_one_mul]
    exact key

/-- The functional equation of the sigma function: for a lattice point `l` and
`H = L.hermitianForm`, `σ (z + l) = sigmaSign L l * exp (H l z + H l l / 2) * σ z`. -/
lemma sigma_add_of_mem_lattice {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.σ (z + l) = sigmaSign L l * exp (L.hermitianForm l z + L.hermitianForm l l / 2) * L.σ z :=
  sigma_mem_thetaSpace.2 l hl z

/-- There is an odd theta function with derivative `1` at `0` for `L.hermitianForm` and the
multiplier `sigmaSign L` (`1` on twice the lattice, `-1` elsewhere). -/
lemma exists_odd_mem_thetaSpace_deriv_eq_one :
    ∃ f ∈ L.hermitianForm.thetaSpace (sigmaSign L), Function.Odd f ∧ deriv f 0 = 1 :=
  ⟨L.σ, sigma_mem_thetaSpace, sigma_neg, deriv_sigma_zero⟩

/-- At every point `z` of the period lattice of `L`, the derivative of the sigma function `L.σ` is
non-zero, so the zeros of `L.σ` are simple. -/
lemma deriv_sigma_ne_zero {z : ℂ} (hz : z ∈ L.lattice) : deriv L.σ z ≠ 0 := by
  have h := deriv_add_of_rule (L := L) (F := L.σ) differentiable_sigma (z := 0)
    (sigma_add_of_mem_lattice hz) sigma_apply_zero
  rw [zero_add, deriv_sigma_zero, mul_one] at h
  rw [h]
  refine mul_ne_zero ?_ (exp_ne_zero _)
  exact IsAppellHumbert.ne_zero (L := L.lattice) (B := L.hermitianForm) (χ := sigmaSign L) hz

/-! ### Theta functions of degree one -/

/-- The theta functions for `(H, sigmaSign)` are the multiples of `σ`. -/
lemma exists_eq_smul_sigma (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L)) :
    ∃ c : ℂ, f = c • L.σ := by
  have h1 : finrank ℂ (L.hermitianForm.thetaSpace (sigmaSign L)) = 1 := by
    have := IsAppellHumbert.finrank_thetaSpace_nsmul (L := L) (χ := sigmaSign L) (m := 1)
    rwa [one_nsmul, pow_one] at this
  have ne : (⟨L.σ, sigma_mem_thetaSpace⟩ : L.hermitianForm.thetaSpace (sigmaSign L)) ≠ 0 :=
    fun h ↦ L.sigma_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ ne).1 h1 ⟨f, hf⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Every theta function of degree one is a multiple of a twisted translate of `σ`. -/
lemma exists_eq_smul_thetaShift_sigma [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) :
    ∃ b c : ℂ, (∀ l ∈ L.lattice, χ l = sigmaSign L l * L.hermitianForm.riemannPhase l b) ∧
      f = c • L.hermitianForm.thetaShift b L.σ := by
  have unit (l : ℂ) (hl : l ∈ L.lattice) : ‖χ l / sigmaSign L l‖ = 1 := by
    rw [norm_div, IsAppellHumbert.norm_eq_one (L := L.lattice) (B := L.hermitianForm)
      (χ := χ) l hl, IsAppellHumbert.norm_eq_one (L := L.lattice) (B := L.hermitianForm)
      (χ := sigmaSign L) l hl, div_one]
  set θ₁ := arg (χ L.ω₁ / sigmaSign L L.ω₁) with h1
  set θ₂ := arg (χ L.ω₂ / sigmaSign L L.ω₂) with h2
  obtain ⟨k, hk, h_riem⟩ := exists_riemannForm_periods_eq_sign L
  have hk2 : (k : ℝ) * k = 1 := by fin_cases hk <;> simp
  set b : ℂ := (-(k * θ₂) / (2 * Real.pi)) • L.ω₁ + (k * θ₁ / (2 * Real.pi)) • L.ω₂ with hb
  have hs : L.hermitianForm.riemannForm L.ω₂ L.ω₁ = -(k : ℝ) := by
    rw [riemannForm_swap L.ω₁ L.ω₂, h_riem]
  have E1 : L.hermitianForm.riemannForm L.ω₁ b = θ₁ / (2 * Real.pi) := by
    rw [hb, map_add, map_smul, map_smul, riemannForm_self, h_riem, smul_zero, zero_add,
      smul_eq_mul]
    linear_combination (θ₁ / (2 * Real.pi)) * hk2
  have E2 : L.hermitianForm.riemannForm L.ω₂ b = θ₂ / (2 * Real.pi) := by
    rw [hb, map_add, map_smul, map_smul, riemannForm_self, hs, smul_zero, add_zero, smul_eq_mul]
    linear_combination (θ₂ / (2 * Real.pi)) * hk2
  have gen (ω : ℂ) (hω : ω ∈ L.lattice) (θ : ℝ) (hθ : θ = arg (χ ω / sigmaSign L ω))
      (hE : L.hermitianForm.riemannForm ω b = θ / (2 * Real.pi)) :
      χ ω = sigmaSign L ω * L.hermitianForm.riemannPhase ω b := by
    have hε : sigmaSign L ω ≠ 0 := left_ne_zero_of_mul_eq_one (sigmaSign_mul_self L ω)
    have hphase : L.hermitianForm.riemannPhase ω b = χ ω / sigmaSign L ω := by
      have h := norm_mul_exp_arg_mul_I (χ ω / sigmaSign L ω)
      rw [unit ω hω, ofReal_one, one_mul, ← hθ] at h
      rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, hE, ← h]
      congr 1
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp <;> ring
    rw [hphase, mul_div_cancel₀ _ hε]
  have inst : IsAppellHumbert L.hermitianForm
      (fun l : ℂ ↦ sigmaSign L l * L.hermitianForm.riemannPhase l b) :=
    IsAppellHumbert.mul_riemannPhase (L := L.lattice) (B := L.hermitianForm) (χ := sigmaSign L)
      b L.hermitianForm
  have agree : ∀ l ∈ L.lattice,
      χ l = sigmaSign L l * L.hermitianForm.riemannPhase l b :=
    IsAppellHumbert.multiplier_eq_of_periods (L := L)
      (ψ := fun l : ℂ ↦ sigmaSign L l * L.hermitianForm.riemannPhase l b)
      (gen _ L.ω₁_mem_lattice θ₁ h1 E1) (gen _ L.ω₂_mem_lattice θ₂ h2 E2)
  have hT : L.hermitianForm.thetaShift b L.σ ∈ L.hermitianForm.thetaSpace χ := by
    have h := IsAppellHumbert.thetaShift_mem (L := L.lattice) (B := L.hermitianForm)
      (χ := sigmaSign L) sigma_mem_thetaSpace b
    exact ⟨h.1, fun l hl z ↦ by rw [agree l hl]; exact h.2 l hl z⟩
  have hT0 : L.hermitianForm.thetaShift b L.σ ≠ 0 := fun h ↦ L.sigma_ne_zero <| funext fun z ↦ by
    have := congrFun h (z - b)
    rw [thetaShift_apply, sub_add_cancel] at this
    exact (mul_eq_zero.1 this).resolve_left (exp_ne_zero _)
  have h1' : finrank ℂ (L.hermitianForm.thetaSpace χ) = 1 := by
    have := IsAppellHumbert.finrank_thetaSpace_nsmul (L := L) (χ := χ) (m := 1)
    rwa [one_nsmul, pow_one] at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, hT⟩ : L.hermitianForm.thetaSpace χ)
    (fun h ↦ hT0 (congrArg Subtype.val h))).1 h1' ⟨f, hf⟩
  exact ⟨b, c, agree, (congrArg Subtype.val hc).symm⟩

/-- A theta function of degree one with `f 0 = 0` is a multiple of `σ`; if it is not zero, its
multiplier is `sigmaSign` on the lattice. -/
lemma theta_eq_smul_sigma [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_zero : f 0 = 0) :
    ∃ c : ℂ, f = c • L.σ ∧ (c ≠ 0 → ∀ l ∈ L.lattice, χ l = sigmaSign L l) := by
  obtain ⟨b, c, agree, hfc⟩ := exists_eq_smul_thetaShift_sigma hf
  by_cases hc : c = 0
  · exact ⟨0, by rw [hfc, hc, zero_smul, zero_smul], fun h ↦ absurd rfl h⟩
  have hb : b ∈ L.lattice := by
    have := congrFun hfc 0
    rw [hf_zero, Pi.smul_apply, thetaShift_apply, zero_add, smul_eq_mul] at this
    exact sigma_eq_zero_iff.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left hc)
      ).resolve_left (exp_ne_zero _))
  have hphase (l : ℂ) (hl : l ∈ L.lattice) : L.hermitianForm.riemannPhase l b = 1 := by
    have le : L.lattice ≤ L.hermitianForm.dualLattice :=
      IsAppellHumbert.le_dualLattice (χ := sigmaSign L)
    obtain ⟨n, hn⟩ : ∃ n : ℤ, L.hermitianForm.riemannForm l b = n := le hl b hb
    rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, hn, ofReal_intCast, mul_comm,
      exp_int_mul_two_pi_mul_I]
  refine ⟨c * sigmaSign L b, ?_, fun _ l hl ↦ by rw [agree l hl, hphase l hl, mul_one]⟩
  rw [hfc, thetaShift_of_mem sigma_mem_thetaSpace hb, smul_smul]

/-- For Appell–Humbert data `(L.hermitianForm, χ)`, the zeros of a theta function `f ≠ 0` with
`f 0 = 0` are the lattice points. -/
lemma IsAppellHumbert.theta_eq_zero_iff_mem_lattice [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) {z : ℂ} :
    f z = 0 ↔ z ∈ L.lattice := by
  obtain ⟨c, rfl, -⟩ := theta_eq_smul_sigma hf hf_zero
  have hc : c ≠ 0 := fun h ↦ hf_ne (by rw [h, zero_smul])
  rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc, sigma_eq_zero_iff]

/-- For Appell–Humbert data `(L.hermitianForm, χ)`, a theta function `f ≠ 0` with `f 0 = 0` has
simple zeros at the lattice points. -/
lemma IsAppellHumbert.deriv_theta_ne_zero [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) {z : ℂ}
    (hz : z ∈ L.lattice) : deriv f z ≠ 0 := by
  obtain ⟨c, rfl, -⟩ := theta_eq_smul_sigma hf hf_zero
  have hc : c ≠ 0 := fun h ↦ hf_ne (by rw [h, zero_smul])
  have hd : deriv (c • L.σ) z = c * deriv L.σ z := by
    show deriv (fun y ↦ c * L.σ y) z = _
    rw [deriv_const_mul_field]
  rw [hd]
  exact mul_ne_zero hc (deriv_sigma_ne_zero hz)

/-- For Appell–Humbert data `(L.hermitianForm, χ)` and a theta function `f ≠ 0` with `f 0 = 0`,
the functions `℘ f²` and `f` have no common zero. -/
lemma IsAppellHumbert.weierstrassPMulSq_ne_zero [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) {z : ℂ}
    (hz : f z = 0) : L.weierstrassPMulSq f z ≠ 0 := by
  have hm := (theta_eq_zero_iff_mem_lattice hf hf_ne hf_zero).1 hz
  rw [weierstrassPMulSq_of_mem hm]
  exact pow_ne_zero 2 (deriv_theta_ne_zero hf hf_ne hf_zero hm)

/-- `℘ σ²` is a theta function of degree two. -/
lemma weierstrassPMulSq_sigma_mem_thetaSpace :
    L.weierstrassPMulSq L.σ ∈ (2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2) := by
  refine ⟨differentiable_weierstrassPMulSq differentiable_sigma
    (fun l hl ↦ sigma_eq_zero_iff.2 hl), fun l hl z ↦ ?_⟩
  have hε : (sigmaSign L ^ 2) l = 1 := by rw [Pi.pow_apply, sq, sigmaSign_mul_self]
  rw [hε, one_mul, exp_two_hermitianForm]
  by_cases hz : z ∈ L.lattice
  · rw [weierstrassPMulSq_of_mem (add_mem hz hl), weierstrassPMulSq_of_mem hz,
      deriv_add_of_rule (L := L) differentiable_sigma (sigma_add_of_mem_lattice hl)
        (sigma_eq_zero_iff.2 hz)]
    linear_combination (exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 *
      deriv L.σ z ^ 2 * (sq (sigmaSign L l))) + (exp (L.hermitianForm l z +
      L.hermitianForm l l / 2) ^ 2 * deriv L.σ z ^ 2) * sigmaSign_mul_self L l
  · have hzl : z + l ∉ L.lattice := by rwa [add_mem_cancel_right hl]
    have per : ℘[L] (z + l) = ℘[L] z := L.weierstrassP_add_coe z ⟨l, hl⟩
    rw [weierstrassPMulSq_of_notMem hzl, weierstrassPMulSq_of_notMem hz, per,
      sigma_add_of_mem_lattice hl]
    linear_combination (℘[L] z * exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 *
      L.σ z ^ 2) * sigmaSign_mul_self L l

/-- The multiplier of a theta space only matters on the lattice. -/
lemma thetaSpace_congr_multiplier {B : ThetaTori.LatticeForm L.lattice} {ψ : ℂ → ℂ}
    (h : ∀ l ∈ L.lattice, χ l = ψ l) : B.thetaSpace χ = B.thetaSpace ψ := by
  ext F
  exact and_congr_right fun _ ↦ forall₂_congr fun l hl ↦ by rw [h l hl]

/-- If `f` is a theta function for `(H, χ)` with `f 0 = 0`, then `℘ f²` is a theta function for
`(2 H, χ²)`. Here `H` is `L.hermitianForm`. -/
lemma weierstrassPMulSq_mem_thetaSpace
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_zero : f 0 = 0) :
    L.weierstrassPMulSq f ∈ (2 • L.hermitianForm).thetaSpace (χ ^ 2) := by
  have van : ∀ l ∈ L.lattice, f l = 0 := fun _ hl ↦ theta_eq_zero_of_mem_lattice hf hf_zero hl
  refine ⟨differentiable_weierstrassPMulSq hf.1 van, fun l hl z ↦ ?_⟩
  rw [Pi.pow_apply, exp_two_hermitianForm]
  by_cases hz : z ∈ L.lattice
  · rw [weierstrassPMulSq_of_mem (add_mem hz hl), weierstrassPMulSq_of_mem hz,
      deriv_add_of_rule (L := L) hf.1 (hf.2 l hl) (van z hz)]
    ring
  · have hzl : z + l ∉ L.lattice := by rwa [add_mem_cancel_right hl]
    have per : ℘[L] (z + l) = ℘[L] z := L.weierstrassP_add_coe z ⟨l, hl⟩
    rw [weierstrassPMulSq_of_notMem hzl, weierstrassPMulSq_of_notMem hz, per, hf.2 l hl z]
    ring

/-- If an entire function `f ≠ 0` vanishes on the lattice, then `f²` and `℘ f²` are linearly
independent. -/
lemma linearIndependent_sq_weierstrassPMulSq (f_diff : Differentiable ℂ f) (hf_ne : f ≠ 0)
    (f_lattice : ∀ l ∈ L.lattice, f l = 0) :
    LinearIndependent ℂ ![f ^ 2, L.weierstrassPMulSq f] := by
  rw [LinearIndependent.pair_iff' (pow_ne_zero 2 hf_ne)]
  intro c hc
  -- `℘` has a pole at `0`, so `℘ ≠ c` near `0`, where then `f = 0`
  have pole : Filter.Tendsto ℘[L] (nhdsWithin 0 {0}ᶜ) (Bornology.cobounded ℂ) :=
    tendsto_cobounded_of_meromorphicOrderAt_neg (by
      rw [L.order_weierstrassP 0 (zero_mem _)]
      decide)
  have near : ∀ᶠ z : ℂ in nhdsWithin 0 {0}ᶜ, f z = 0 := by
    filter_upwards [pole.eventually_ne_cobounded c] with z hz
    by_cases hm : z ∈ L.lattice
    · exact f_lattice z hm
    have := congrFun hc z
    rw [weierstrassPMulSq_of_notMem hm, Pi.smul_apply, Pi.pow_apply, smul_eq_mul] at this
    by_contra h
    exact hz (mul_right_cancel₀ (pow_ne_zero 2 h) this).symm
  have an : AnalyticOnNhd ℂ f univ := fun z _ ↦ f_diff.analyticAt z
  exact hf_ne (funext fun z ↦
    an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0)
      near.frequently (mem_univ z))

/-- The functions `℘ σ²` and `σ²` span the theta functions for `(2H, sigmaSign²)`. -/
lemma thetaSpace_two_eq_span_sigma :
    (2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2) =
      span ℂ {L.weierstrassPMulSq L.σ, L.σ ^ 2} := by
  have dim : finrank ℂ ((2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2)) = 2 :=
    IsAppellHumbert.finrank_thetaSpace_nsmul
  have : FiniteDimensional ℂ ((2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2)) :=
    FiniteDimensional.of_finrank_pos (by omega)
  have sq_mem : L.σ ^ 2 ∈ (2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2) := by
    refine ⟨differentiable_sigma.pow 2, fun l hl z ↦ ?_⟩
    rw [Pi.pow_apply, Pi.pow_apply, Pi.pow_apply, sigma_add_of_mem_lattice hl,
      exp_two_hermitianForm]
    ring
  have le : span ℂ {L.weierstrassPMulSq L.σ, L.σ ^ 2} ≤
      (2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2) :=
    span_le.2 (pair_subset weierstrassPMulSq_sigma_mem_thetaSpace sq_mem)
  have ind := linearIndependent_sq_weierstrassPMulSq (L := L) differentiable_sigma
    L.sigma_ne_zero (fun l hl ↦ sigma_eq_zero_iff.2 hl)
  have rank : finrank ℂ (span ℂ {L.weierstrassPMulSq L.σ, L.σ ^ 2}) = 2 := by
    rw [pair_comm, ← Matrix.range_cons_cons_empty (L.σ ^ 2) (L.weierstrassPMulSq L.σ) ![],
      finrank_span_eq_card ind, Fintype.card_fin]
  exact (eq_of_le_of_finrank_le le (by omega)).symm

/-- For Appell–Humbert data `(H, χ)` with `H = L.hermitianForm` and a theta function `f ≠ 0` with
`f 0 = 0`, the functions `℘ f²` (`L.weierstrassPMulSq f`) and `f²` span the theta functions for
`(2 H, χ²)`. -/
lemma IsAppellHumbert.thetaSpace_two_eq_span_pair [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) :
    (2 • L.hermitianForm).thetaSpace (χ ^ 2) = span ℂ {L.weierstrassPMulSq f, f ^ 2} := by
  obtain ⟨c, rfl, hχ⟩ := theta_eq_smul_sigma hf hf_zero
  have hc : c ≠ 0 := fun h ↦ hf_ne (by rw [h, zero_smul])
  have hu : IsUnit (c ^ 2) := (pow_ne_zero 2 hc).isUnit
  rw [thetaSpace_congr_multiplier (L := L) (χ := χ ^ 2) (ψ := sigmaSign L ^ 2)
      fun l hl ↦ by rw [Pi.pow_apply, Pi.pow_apply, hχ hc l hl],
    thetaSpace_two_eq_span_sigma, weierstrassPMulSq_smul, smul_pow, span_insert, span_insert,
    span_singleton_smul_eq hu, span_singleton_smul_eq hu]

/-- Let `(H, χ)` be Appell–Humbert data with `H = L.hermitianForm` and `f ≠ 0` a theta function for
them with `f 0 = 0`. Then the zeros of `f` are the lattice points, they are simple, and `℘ f²` and
`f²` span the theta functions for `(2 H, χ²)`. -/
lemma IsAppellHumbert.thetaSpace_two_eq_span [IsAppellHumbert L.hermitianForm χ]
    (hf : f ∈ L.hermitianForm.thetaSpace χ) (hf_ne : f ≠ 0) (hf_zero : f 0 = 0) :
    (∀ z : ℂ, f z = 0 ↔ z ∈ L.lattice) ∧
    (∀ z ∈ L.lattice, deriv f z ≠ 0) ∧
    (2 • L.hermitianForm).thetaSpace (χ ^ 2) = span ℂ {L.weierstrassPMulSq f, f ^ 2} :=
  ⟨fun _ ↦ theta_eq_zero_iff_mem_lattice hf hf_ne hf_zero,
    fun _ ↦ deriv_theta_ne_zero hf hf_ne hf_zero, thetaSpace_two_eq_span_pair hf hf_ne hf_zero⟩

/-- If `f` is a theta function for `L.hermitianForm` and `sigmaSign L`, then so is `z ↦ f (-z)`. -/
lemma comp_neg_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L)) :
    (fun z : ℂ ↦ f (-z)) ∈ L.hermitianForm.thetaSpace (sigmaSign L) := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_sigma hf
  have e : (fun z : ℂ ↦ (c • L.σ) (-z)) = (-c) • L.σ := funext fun z ↦ by simp
  rw [e]
  exact Submodule.smul_mem _ _ sigma_mem_thetaSpace

/-- For `l = m ω₁ + ω₂`, a theta function `f` for `L.hermitianForm` and `sigmaSign L` satisfies
`f (l / 2) = -f (-l / 2)`. -/
lemma theta_half_period_eq_neg (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L)) (m : ℤ) :
    f ((m * L.ω₁ + L.ω₂) / 2) = -f (-((m * L.ω₁ + L.ω₂) / 2)) := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_sigma hf
  simp only [Pi.smul_apply, sigma_neg, smul_neg, neg_neg]

/-- A theta function `f ≠ 0` for `L.hermitianForm` and the multiplier `sigmaSign L` is not even. -/
lemma not_even_of_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L))
    (hf_ne : f ≠ 0) : ¬ Function.Even f := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_sigma hf
  intro h
  refine hf_ne (funext fun z ↦ ?_)
  have := h z
  simp only [Pi.smul_apply, sigma_neg, smul_neg] at this
  exact CharZero.neg_eq_self_iff.1 this

/-- For a theta function `f ≠ 0` for `L.hermitianForm` and the multiplier `sigmaSign L`, the
function `z ↦ f z - f (-z)` is not zero. -/
lemma sub_comp_neg_ne_zero_of_mem_thetaSpace (hf : f ∈ L.hermitianForm.thetaSpace (sigmaSign L))
    (hf_ne : f ≠ 0) :
    (f - fun z : ℂ ↦ f (-z)) ≠ 0 :=
  fun h_zero ↦ not_even_of_mem_thetaSpace hf hf_ne fun z ↦
    (sub_eq_zero.1 (congrFun h_zero z)).symm

/-! ### Liouville identities -/

/-- For every v the function z ↦ σ(z + v)σ(z − v) is a theta function for twice the hermitian form
of the lattice and the square of the multiplier of σ. -/
lemma sigma_add_mul_sigma_sub_mem_thetaSpace (v : ℂ) :
    (fun z : ℂ ↦ L.σ (z + v) * L.σ (z - v)) ∈
      (2 • L.hermitianForm).thetaSpace (sigmaSign L ^ 2) := by
  have hF : Differentiable ℂ fun z : ℂ ↦ L.σ (z + v) * L.σ (z - v) :=
    (differentiable_sigma.comp (by fun_prop)).mul (differentiable_sigma.comp (by fun_prop))
  refine ⟨hF, fun l hl z ↦ ?_⟩
  have exponent : exp (L.hermitianForm l (z + v) + L.hermitianForm l l / 2) *
      exp (L.hermitianForm l (z - v) + L.hermitianForm l l / 2) =
      exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    rw [map_add, map_sub]
    ring
  have hε : (sigmaSign L ^ 2) l = sigmaSign L l * sigmaSign L l := by rw [Pi.pow_apply, sq]
  show L.σ (z + l + v) * L.σ (z + l - v) = _
  rw [add_right_comm z l v, add_sub_right_comm z l v, sigma_add_of_mem_lattice hl,
    sigma_add_of_mem_lattice hl, exp_two_hermitianForm, hε]
  linear_combination (sigmaSign L l * sigmaSign L l * L.σ (z + v) * L.σ (z - v)) * exponent

/-- An entire function with the quasi-periods of `σ²` and a double zero at `0` is a multiple of
`σ²`: the quotient is periodic and entire. -/
lemma eq_smul_sigma_sq {N : ℂ → ℂ} (hN : Differentiable ℂ N)
    (rule : ∀ l ∈ L.lattice, ∀ z : ℂ,
      N (z + l) = exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 * N z)
    (h0 : N 0 = 0) (h1 : deriv N 0 = 0) : ∃ c : ℂ, N = c • L.σ ^ 2 := by
  classical
  have hd {F : ℂ → ℂ} (hF : Differentiable ℂ F) : Differentiable ℂ (dslope F 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hF.differentiableOn)
  set S := dslope L.σ 0 with hS
  set M := dslope (dslope N 0) 0 with hM
  have σS (z : ℂ) : L.σ z = z * S z := by
    have := sub_smul_dslope L.σ 0 z
    rw [sub_zero, sigma_apply_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have NM (z : ℂ) : N z = z ^ 2 * M z := by
    have a := sub_smul_dslope N 0 z
    have b := sub_smul_dslope (dslope N 0) 0 z
    rw [sub_zero, h0, sub_zero, smul_eq_mul] at a
    rw [sub_zero, dslope_same, h1, sub_zero, smul_eq_mul] at b
    rw [← a, ← b]
    show z * (z * M z) = z ^ 2 * M z
    ring
  have S0 : S 0 = 1 := by rw [hS, dslope_same, deriv_sigma_zero]
  set h : ℂ → ℂ := fun z ↦ if z ∈ L.lattice then M 0 else N z / L.σ z ^ 2 with hh
  have per (z : ℂ) (l : ℂ) (hl : l ∈ L.lattice) : h (z + l) = h z := by
    by_cases hz : z ∈ L.lattice
    · simp only [hh, if_pos hz, if_pos (add_mem hz hl)]
    have hzl : z + l ∉ L.lattice := by rwa [add_mem_cancel_right hl]
    have σ2 : L.σ (z + l) ^ 2 =
        exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 * L.σ z ^ 2 := by
      rw [sigma_add_of_mem_lattice hl]
      linear_combination (exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 * L.σ z ^ 2) *
        sigmaSign_mul_self L l
    simp only [hh, if_neg hz, if_neg hzl]
    rw [rule l hl, σ2, mul_div_mul_left _ _ (pow_ne_zero 2 (exp_ne_zero _))]
  have at0 : DifferentiableAt ℂ h 0 := by
    have hq : DifferentiableAt ℂ (fun w ↦ M w / S w ^ 2) 0 :=
      (hd (hd hN) 0).div ((hd differentiable_sigma 0).pow 2) (by simp [S0])
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with w hw
    by_cases hw0 : w = 0
    · simp only [hh, hw0, if_pos (zero_mem L.lattice), S0, one_pow, div_one]
    have hwm : w ∉ L.lattice := fun hm ↦ hw ⟨hm, hw0⟩
    simp only [hh, if_neg hwm]
    rw [NM w, σS w, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hw0)]
  have diff : Differentiable ℂ h := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have e : h = fun w ↦ h (w - z) := funext fun w ↦ by
        have := per (w - z) z hz
        rwa [sub_add_cancel] at this
      rw [e]
      exact at0.comp_of_eq z (by fun_prop) (sub_self z)
    · have hq : DifferentiableAt ℂ (fun w ↦ N w / L.σ w ^ 2) z :=
        (hN z).div ((differentiable_sigma z).pow 2)
          (pow_ne_zero 2 (mt sigma_eq_zero_iff.1 hz))
      refine hq.congr_of_eventuallyEq ?_
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact if_neg hw
  refine ⟨M 0, funext fun z ↦ ?_⟩
  rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  by_cases hz : z ∈ L.lattice
  · have := rule z hz 0
    rw [zero_add, h0, mul_zero] at this
    rw [this, sigma_eq_zero_iff.2 hz, zero_pow two_ne_zero, mul_zero]
  · have := L.eq_apply_zero_of_periodic h diff per z
    simp only [hh, if_neg hz, if_pos (zero_mem L.lattice)] at this
    exact (div_eq_iff (pow_ne_zero 2 (mt sigma_eq_zero_iff.1 hz))).1 this

/-- The derivative of an even function vanishes at `0`. -/
lemma deriv_zero_of_even {F : ℂ → ℂ} (h : ∀ z, F (-z) = F z) : deriv F 0 = 0 := by
  have := deriv_comp_neg F (0 : ℂ)
  rw [funext h, neg_zero] at this
  exact CharZero.eq_neg_self_iff.1 this

lemma weierstrassPMulSq_sigma_neg (z : ℂ) :
    L.weierstrassPMulSq L.σ (-z) = L.weierstrassPMulSq L.σ z := by
  by_cases hz : z ∈ L.lattice
  · have hd : deriv L.σ (-z) = deriv L.σ z := by
      have h := deriv_comp_neg L.σ z
      have e : (fun w : ℂ ↦ L.σ (-w)) = fun w ↦ -L.σ w := funext sigma_neg
      rw [e, deriv.fun_neg] at h
      exact (neg_injective h).symm
    rw [weierstrassPMulSq_of_mem (neg_mem hz), weierstrassPMulSq_of_mem hz, hd]
  · rw [weierstrassPMulSq_of_notMem (mt neg_mem_iff.1 hz), weierstrassPMulSq_of_notMem hz,
      weierstrassP_neg, sigma_neg, neg_sq]

/-- The addition formula of the sigma function: for `u` and `v` off the lattice,
`σ (u + v) σ (u - v) = (℘ v - ℘ u) σ(u)² σ(v)²`. -/
lemma sigma_add_mul_sigma_sub {u v : ℂ} (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) :
    L.σ (u + v) * L.σ (u - v) = (℘[L] v - ℘[L] u) * (L.σ u ^ 2 * L.σ v ^ 2) := by
  -- the difference of the two sides, as a function of `u`, has a double zero at `0`
  set P := L.weierstrassPMulSq L.σ with hP
  set N : ℂ → ℂ := fun z ↦ L.σ (z + v) * L.σ (z - v) + L.σ v ^ 2 * P z
    - (℘[L] v * L.σ v ^ 2) * L.σ z ^ 2 with hNdef
  have hA := sigma_add_mul_sigma_sub_mem_thetaSpace (L := L) v
  have hB := weierstrassPMulSq_sigma_mem_thetaSpace (L := L)
  have hNd : Differentiable ℂ N :=
    (hA.1.add (hB.1.const_mul _)).sub ((differentiable_sigma.pow 2).const_mul _)
  have hε (l : ℂ) : (sigmaSign L ^ 2) l = 1 := by rw [Pi.pow_apply, sq, sigmaSign_mul_self]
  have rule (l : ℂ) (hl : l ∈ L.lattice) (z : ℂ) :
      N (z + l) = exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 * N z := by
    have a := hA.2 l hl z
    have b := hB.2 l hl z
    simp only [hε, one_mul, exp_two_hermitianForm] at a b
    have c : L.σ (z + l) ^ 2 =
        exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 * L.σ z ^ 2 := by
      rw [sigma_add_of_mem_lattice hl]
      linear_combination (exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 * L.σ z ^ 2) *
        sigmaSign_mul_self L l
    simp only [hNdef, hP]
    rw [a, b, c]
    ring
  have even (z : ℂ) : N (-z) = N z := by
    have e : L.σ (-z + v) * L.σ (-z - v) = L.σ (z + v) * L.σ (z - v) := by
      rw [show -z + v = -(z - v) by ring, show -z - v = -(z + v) by ring, sigma_neg, sigma_neg]
      ring
    simp only [hNdef, hP]
    rw [e, weierstrassPMulSq_sigma_neg, sigma_neg, neg_sq]
  have h0 : N 0 = 0 := by
    simp only [hNdef, hP, zero_add, zero_sub, sigma_neg, sigma_apply_zero,
      weierstrassPMulSq_of_mem (zero_mem L.lattice), deriv_sigma_zero]
    ring
  obtain ⟨c, hc⟩ := eq_smul_sigma_sq hNd rule h0 (deriv_zero_of_even even)
  have hc0 : c = 0 := by
    have := congrFun hc v
    simp only [hNdef, hP, sub_self, sigma_apply_zero, mul_zero, zero_add,
      weierstrassPMulSq_of_notMem hv, Pi.smul_apply, Pi.pow_apply, smul_eq_mul] at this
    have h2 : c * L.σ v ^ 2 = 0 := by linear_combination -this
    exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero 2 (mt sigma_eq_zero_iff.1 hv))
  have := congrFun hc u
  simp only [hNdef, hP, hc0, zero_smul, Pi.zero_apply, weierstrassPMulSq_of_notMem hu] at this
  linear_combination this

end New

end SigmaFunction

/-!
## Points of the Weierstrass cubic and derivatives of ℘
-/

section WeierstrassP

open Complex PeriodPair Set Submodule New

/-- Every complex solution (x, y) of y² = 4x³ − g₂x − g₃ is (℘(z), ℘′(z)) for some z outside the
lattice of L. -/
lemma PeriodPair.exists_weierstrassP_eq_of_cubic (L : PeriodPair) (x y : ℂ)
    (h_cubic : y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃) :
    ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x ∧ ℘'[L] z = y := by
  -- `℘` takes the value `x`: otherwise `1 / (℘ - x)` is entire and periodic
  obtain ⟨z, hz, h_wp⟩ : ∃ z : ℂ, z ∉ L.lattice ∧ ℘[L] z = x := by
    by_contra! hne
    set D : ℂ → ℂ := fun z ↦ L.weierstrassPMulSq L.σ z - x * L.σ z ^ 2 with hD
    have D0 (z : ℂ) : D z ≠ 0 := by
      by_cases hz : z ∈ L.lattice
      · simp only [hD, weierstrassPMulSq_of_mem hz, sigma_eq_zero_iff.2 hz,
          zero_pow two_ne_zero, mul_zero, sub_zero]
        exact pow_ne_zero 2 (deriv_sigma_ne_zero hz)
      · have e : D z = (℘[L] z - x) * L.σ z ^ 2 := by
          simp only [hD, weierstrassPMulSq_of_notMem hz]
          ring
        rw [e]
        exact mul_ne_zero (sub_ne_zero.2 (hne z hz))
          (pow_ne_zero 2 (mt sigma_eq_zero_iff.1 hz))
    set h : ℂ → ℂ := fun z ↦ L.σ z ^ 2 / D z with hh
    have diff : Differentiable ℂ h := fun z ↦
      ((differentiable_sigma z).pow 2).div
        ((weierstrassPMulSq_sigma_mem_thetaSpace.1 z).sub
          (((differentiable_sigma z).pow 2).const_mul x)) (D0 z)
    have per (z : ℂ) (l : ℂ) (hl : l ∈ L.lattice) : h (z + l) = h z := by
      have hB := (weierstrassPMulSq_sigma_mem_thetaSpace (L := L)).2 l hl z
      have hε : (sigmaSign L ^ 2) l = 1 := by rw [Pi.pow_apply, sq, sigmaSign_mul_self]
      rw [hε, one_mul, exp_two_hermitianForm] at hB
      have c : L.σ (z + l) ^ 2 =
          exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 * L.σ z ^ 2 := by
        rw [sigma_add_of_mem_lattice hl]
        linear_combination (exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 *
          L.σ z ^ 2) * sigmaSign_mul_self L l
      have d : D (z + l) =
          exp (L.hermitianForm l z + L.hermitianForm l l / 2) ^ 2 * D z := by
        simp only [hD]
        rw [hB, c]
        ring
      simp only [hh]
      rw [c, d, mul_div_mul_left _ _ (pow_ne_zero 2 (exp_ne_zero _))]
    have w : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
    have := L.eq_apply_zero_of_periodic h diff per (L.ω₁ / 2)
    simp only [hh, sigma_apply_zero, zero_pow two_ne_zero, zero_div] at this
    exact (div_ne_zero (pow_ne_zero 2 (mt sigma_eq_zero_iff.1 w)) (D0 _)) this
  have h_sq : ℘'[L] z ^ 2 = y ^ 2 := by rw [L.derivWeierstrassP_sq z hz, h_wp, h_cubic]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h_sq with h_pos | h_neg
  · exact ⟨z, hz, h_wp, h_pos⟩
  · exact ⟨-z, mt neg_mem_iff.1 hz, by rw [weierstrassP_neg, h_wp],
      by rw [derivWeierstrassP_neg, h_neg, neg_neg]⟩

@[fun_prop]
lemma New.analyticAt_weierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ ℘[L] z :=
  L.analyticOnNhd_weierstrassP z hz

@[fun_prop]
lemma New.analyticAt_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ ℘'[L] z :=
  L.analyticOnNhd_derivWeierstrassP z hz

/-- Duplication formula for the sigma function σ of L: for z outside the lattice,
σ(2z) = −℘′(z)·σ(z)⁴. -/
lemma New.sigma_two_mul (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    L.σ (2 * z) = -℘'[L] z * L.σ z ^ 4 := by
  -- the derivative in `u` of the addition formula at `u = v = z`
  have left : HasDerivAt (fun u : ℂ ↦ L.σ (u + z) * L.σ (u - z)) (L.σ (z + z)) z := by
    have a : HasDerivAt (fun u : ℂ ↦ L.σ (u + z)) (deriv L.σ (z + z)) z :=
      (differentiable_sigma (z + z)).hasDerivAt.comp_add_const z z
    have b : HasDerivAt (fun u : ℂ ↦ L.σ (u - z)) 1 z := by
      have h0 : HasDerivAt L.σ 1 (z - z) := by
        rw [sub_self]
        have := (differentiable_sigma (L := L) 0).hasDerivAt
        rwa [deriv_sigma_zero] at this
      exact h0.comp_sub_const z z
    refine (a.mul b).congr_deriv ?_
    rw [sub_self, sigma_apply_zero, mul_zero, zero_add, mul_one]
  have right : HasDerivAt (fun u : ℂ ↦ (℘[L] z - ℘[L] u) * (L.σ u ^ 2 * L.σ z ^ 2))
      (-℘'[L] z * L.σ z ^ 4) z := by
    have p : HasDerivAt ℘[L] (℘'[L] z) z := by
      have := (New.analyticAt_weierstrassP L hz).differentiableAt.hasDerivAt
      rwa [deriv_weierstrassP] at this
    have s := (((differentiable_sigma (L := L) z).hasDerivAt.pow 2).mul_const (L.σ z ^ 2))
    refine ((p.const_sub (℘[L] z)).mul s).congr_deriv ?_
    simp only [sub_self, zero_mul, add_zero, Pi.pow_apply]
    ring
  have eq : (fun u : ℂ ↦ L.σ (u + z) * L.σ (u - z)) =ᶠ[nhds z]
      fun u ↦ (℘[L] z - ℘[L] u) * (L.σ u ^ 2 * L.σ z ^ 2) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
    exact sigma_add_mul_sigma_sub hu hz
  rw [two_mul]
  exact left.unique (right.congr_of_eventuallyEq eq)

lemma New.derivWeierstrassP_eq_zero_iff (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    ℘'[L] z = 0 ↔ z + z ∈ L.lattice := by
  rw [← sigma_eq_zero_iff (L := L), ← two_mul, sigma_two_mul L hz, mul_eq_zero, neg_eq_zero,
    or_iff_left (pow_ne_zero 4 (mt sigma_eq_zero_iff.1 hz))]

/-- The second derivative of the Weierstrass function ℘ of L: for z outside the lattice,
℘′′(z) = 6℘(z)² − g₂/2. -/
lemma New.deriv_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by
  have h_open : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  -- true where `℘' ≠ 0`; these points are dense, and both sides are continuous
  set C : Set ℂ := (fun w : ℂ ↦ w + w) ⁻¹' (L.lattice : Set ℂ) with hC
  have : Countable L.lattice := L.latticeEquivProd.toEquiv.injective.countable
  have C_count : C.Countable :=
    (Set.to_countable (L.lattice : Set ℂ)).preimage fun a b h ↦ by
      have h2 : (2 : ℂ) * a = 2 * b := by rw [two_mul, two_mul]; exact h
      exact mul_left_cancel₀ two_ne_zero h2
  have sub : Cᶜ ⊆ (L.lattice : Set ℂ)ᶜ := fun w hw hm ↦ hw (add_mem hm hm)
  have main : EqOn (deriv ℘'[L]) (fun w ↦ 6 * ℘[L] w ^ 2 - L.g₂ / 2) Cᶜ := by
    intro w hw
    have hwm : w ∉ L.lattice := sub hw
    have ne : ℘'[L] w ≠ 0 := fun h ↦ hw ((New.derivWeierstrassP_eq_zero_iff L hwm).1 h)
    have p : HasDerivAt ℘[L] (℘'[L] w) w := by
      have := (New.analyticAt_weierstrassP L hwm).differentiableAt.hasDerivAt
      rwa [deriv_weierstrassP] at this
    have p' := (New.analyticAt_derivWeierstrassP L hwm).differentiableAt.hasDerivAt
    have lhs := p'.pow 2
    have rhs := (((p.pow 3).const_mul 4).sub (p.const_mul L.g₂)).sub_const L.g₃
    have eq : (℘'[L] ^ 2) =ᶠ[nhds w] fun x ↦ 4 * ℘[L] x ^ 3 - L.g₂ * ℘[L] x - L.g₃ := by
      filter_upwards [h_open.mem_nhds hwm] with x hx
      exact L.derivWeierstrassP_sq x hx
    have key := lhs.unique (rhs.congr_of_eventuallyEq eq)
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero ne) ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at key
    linear_combination key
  have c1 : ContinuousOn (deriv ℘'[L]) (L.lattice : Set ℂ)ᶜ := fun w hw ↦
    (New.analyticAt_derivWeierstrassP L hw).deriv.continuousAt.continuousWithinAt
  have c2 : ContinuousOn (fun w ↦ 6 * ℘[L] w ^ 2 - L.g₂ / 2) (L.lattice : Set ℂ)ᶜ := fun w hw ↦
    ((((New.analyticAt_weierstrassP L hw).continuousAt.pow 2).const_mul 6).sub
      continuousAt_const).continuousWithinAt
  exact main.of_subset_closure c1 c2 sub
    (fun w _ ↦ (C_count.dense_compl ℝ).closure_eq ▸ mem_univ w) hz

end WeierstrassP

/-!
## Lattices with complex multiplication and their coordinates

* `New.CMLattice.translatedX`, `New.CMLattice.translatedY`: the coordinates
  `x = ℘(z + t) - ℘(t)` and `y = (℘'(z + t) - a₁ x) / 2`.
-/

section CMLatticeDefs

open Complex PeriodPair ComplexConjugate NumberField

namespace New

/-! ### Taylor series -/

/-- The Taylor series ∑ f⁽ⁿ⁾(0) zⁿ/n! at 0 of a function f : ℂ → ℂ, as a formal power series. -/
def taylorAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

/-- The Taylor series of f at 0 with the ring homomorphism ι : ℂ → K applied to its
coefficients. -/
abbrev taylorVia {K : Type*} [Semiring K] (ι : ℂ →+* K) (f : ℂ → ℂ) : PowerSeries K :=
  (taylorAtZero f).map ι

/-- The linear form ∑ c_i z_i, as a power series in the variables z_i. -/
def linearSeries {ι R : Type*} [Fintype ι] [CommSemiring R] (c : ι → R) : MvPowerSeries ι R :=
  ∑ i : ι, c i • MvPowerSeries.X i

/-! ### Lattices with complex multiplication -/

/-- The complex number ω = (1 + i√d)/2. -/
def quadGen (d : ℕ) : ℂ := (1 + I * √d) / 2

/-- The image in ℂ of the ring of integers of K = ℚ(i√d), as a subring of ℂ. -/
def quadInt (d : ℕ) : Subring ℂ :=
  ((algebraMap (QuadField d) ℂ).comp (algebraMap (𝓞 (QuadField d)) (QuadField d))).range

/-- A lattice `Λ` with a point `t` of order two modulo `Λ`, scaled so that `℘''(t) = 2`, and a
square root `a₁` of `12 ℘(t)`. If `d ≠ 0`, then moreover `Λ` is stable under the ring of integers of
`ℚ(√-d)`, and neither `ω t` nor `ω̄ t` lies in `Λ`, where `ω = (1 + √-d) / 2`. For `d = 0` these two
conditions are void. -/
structure CMLattice (d : ℕ) extends periodPair : PeriodPair where
  /-- The point `t`, of order two modulo the lattice. -/
  t : ℂ
  /-- A square root of `12 ℘(t)`. -/
  a₁ : ℂ
  /-- The scaling of the lattice: `g₂ = 12 ℘(t)² - 4`, which says `℘''(t) = 2` because
  `℘'' = 6 ℘² - g₂ / 2` off the lattice. -/
  g₂_eq : periodPair.g₂ = 12 * ℘[periodPair] t ^ 2 - 4
  /-- If `d ≠ 0`, the lattice is stable under the ring of integers of `ℚ(√-d)`. -/
  mul_mem_of_quadInt [NeZero d] {a : ℂ} :
      a ∈ quadInt d → ∀ ⦃x : ℂ⦄, x ∈ periodPair.lattice → a * x ∈ periodPair.lattice
  /-- `2 t` lies in the lattice. -/
  two_t_mem : t + t ∈ periodPair.lattice
  /-- `t` does not lie in the lattice. -/
  t_notMem : t ∉ periodPair.lattice
  /-- If `d ≠ 0`, neither `ω t` nor `ω̄ t` lies in the lattice, where `ω = (1 + √-d) / 2`. -/
  quadGen_mul_t_notMem [NeZero d] :
      quadGen d * t ∉ periodPair.lattice ∧ conj (quadGen d) * t ∉ periodPair.lattice
  /-- `a₁² = 12 ℘(t)`. -/
  a₁_sq : a₁ ^ 2 = 12 * ℘[periodPair] t

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) (m : ℕ)

/-! ### Sections and the functions θ, x, y -/

/-- The period lattice Λ ⊂ ℂ of `C`. -/
abbrev Λ : Submodule ℤ ℂ := C.lattice

/-- The twisted translation T of degree m by the point y, for the form mH with
H = `C.hermitianForm`: (T f)(z) = exp(−mπ(zȳ + |y|²/2)/A)·f(z + y), A the area of Λ. -/
abbrev twistedTranslate (y : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := (m • C.hermitianForm).thetaShift y f

/-- The multiplier χ : l ↦ ±exp(2πi E(l,t)), with sign + exactly when l/2 ∈ Λ, and E the Riemann
form of H = `C.hermitianForm`. -/
def multiplier (l : ℂ) : ℂ := sigmaSign C.periodPair l * C.hermitianForm.riemannPhase l C.t

/-- The sections of degree m: theta functions for the lattice Λ with hermitian form mH and
multiplier χ^m. -/
abbrev sections : Submodule ℂ (ℂ → ℂ) := (m • C.hermitianForm).thetaSpace (C.multiplier ^ m)

/-- The function z ↦ (T_tσ)(z)/(T_tσ)(0): the twisted translate of the sigma function by the
2-torsion point t, normalised to 1 at 0. -/
def θ (z : ℂ) : ℂ := C.twistedTranslate 1 C.t C.σ z / C.twistedTranslate 1 C.t C.σ 0

/-- The function x(z) = ℘(z + t) − ℘(t) for the lattice Λ and its 2-torsion point t. -/
def translatedX (z : ℂ) : ℂ := ℘[C.periodPair] (z + C.t) - ℘[C.periodPair] C.t

/-- The function y(z) = ½(℘′(z + t) − a₁x(z)), where x(z) = ℘(z + t) − ℘(t). -/
def translatedY (z : ℂ) : ℂ := (℘'[C.periodPair] (z + C.t) - C.a₁ * C.translatedX z) / 2

/-- The entire function G = σ·(σ′θ − σ·(θ′ + ½a₁θ)), written as a pointwise product of functions. It
equals yθ³ off t + Λ, with y = `C.translatedY`. -/
def translatedYThetaCube : ℂ → ℂ := C.σ * (deriv C.σ * C.θ - C.σ * (deriv C.θ + (C.a₁ / 2) • C.θ))

/-- The function `y = C.translatedY` vanishes at `0`, since `℘'` vanishes at the point `t` of order
two. -/
@[simp]
lemma translatedY_zero : C.translatedY 0 = 0 := by
  have h_two : ℘'[C.periodPair] C.t = 0 :=
    (derivWeierstrassP_eq_zero_iff C.periodPair C.t_notMem).2 C.two_t_mem
  have hx : C.translatedX 0 = 0 := by rw [translatedX, zero_add, sub_self]
  rw [translatedY, zero_add, h_two, hx, mul_zero, sub_zero, zero_div]

end CMLattice

end New

end CMLatticeDefs

/-!
## The invariants g₂, g₃, Δ and lattices with given invariants
-/

section LatticeInvariants

open UpperHalfPlane ModularForm ModularFormClass EisensteinSeries PeriodPair Real Complex Filter
  Set
open scoped MatrixGroups Topology

namespace New

/-- The special value ζ(6) = π⁶/945. -/
lemma riemannZeta_six_eq : riemannZeta 6 = π ^ 6 / 945 := by
  rw [show (6 : ℂ) = 2 * (3 : ℕ) by norm_num, riemannZeta_two_mul_nat three_ne_zero,
    show bernoulli 6 = 42⁻¹ by decide +kernel]
  norm_num [Nat.factorial]
  ring

/-- If the lattice of L is a(ℤτ + ℤ), enumerated by e, then for k ≥ 3 the lattice sum `L.G k` of the
k-th inverse powers is 2ζ(k)E_k(τ)/aᵏ, where E_k is the normalised Eisenstein series of weight k. -/
lemma G_eq_riemannZeta_mul_eisenstein {L : PeriodPair} {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ L.lattice}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) {k : ℕ} (hk : 3 ≤ k) :
    L.G k = 2 * riemannZeta k * E hk τ / a ^ k := by
  have hS : ∑' l : L.lattice, ((l : ℂ) ^ k)⁻¹ =
      (a ^ k)⁻¹ * ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
    rw [← tsum_mul_left, ← ((finTwoArrowEquiv ℤ).trans e).tsum_eq]
    refine tsum_congr fun v ↦ ?_
    rw [Equiv.trans_apply, h_enum]
    simp [eisSummand, mul_pow, mul_inv]
  have hE : E hk τ = 1 / 2 * eisensteinSeries (N := 1) 0 k τ := rfl
  rw [PeriodPair.G, hS, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk, hE]
  ring

/-- If the lattice of L is a(ℤτ + ℤ), enumerated by e, then g₂ = (2π/a)⁴ E₄(τ)/12, where E₄ is the
normalised Eisenstein series of weight 4. -/
lemma g₂_eq_eisenstein {L : PeriodPair} {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ L.lattice}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₂ = (2 * π / a) ^ 4 * E₄ τ / 12 := by
  rw [PeriodPair.g₂, G_eq_riemannZeta_mul_eisenstein h_enum (k := 4) (by norm_num),
    show ((4 : ℕ) : ℂ) = 4 by norm_num, riemannZeta_four]
  change 60 * (2 * (π ^ 4 / 90) * E₄ τ / a ^ 4) = _
  ring

/-- If the lattice of L is a(ℤτ + ℤ), enumerated by e, then g₃ = (2π/a)⁶ E₆(τ)/216, where E₆ is the
normalised Eisenstein series of weight 6. -/
lemma g₃_eq_eisenstein {L : PeriodPair} {a : ℂ} {τ : ℍ} {e : ℤ × ℤ ≃ L.lattice}
    (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₃ = (2 * π / a) ^ 6 * E₆ τ / 216 := by
  rw [PeriodPair.g₃, G_eq_riemannZeta_mul_eisenstein h_enum (k := 6) (by norm_num),
    show ((6 : ℕ) : ℂ) = 6 by norm_num, riemannZeta_six_eq]
  change 140 * (2 * (π ^ 6 / 945) * E₆ τ / a ^ 6) = _
  ring

/-- If the lattice of L is a(ℤτ + ℤ), enumerated by e, then g₂³ − 27 g₃² = (2π/a)¹² Δ(τ), where Δ
is the modular discriminant. -/
lemma g₂_pow_three_sub_g₃_sq_eq_discriminant {L : PeriodPair} {a : ℂ} {τ : ℍ}
    {e : ℤ × ℤ ≃ L.lattice} (h_enum : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2)) :
    L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = (2 * π / a) ^ 12 * discriminant τ := by
  rw [g₂_eq_eisenstein h_enum, g₃_eq_eisenstein h_enum, discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

/-- `g₂³ - 27 g₃² ≠ 0`: the three values of `℘` at the half periods are distinct roots of the
cubic. -/
lemma weierstrass_disc_ne_zero (L : PeriodPair) : g₂ L ^ 3 - 27 * g₃ L ^ 2 ≠ 0 := by
  have half (m n : ℤ) (h : ¬(Even m ∧ Even n)) : (m * L.ω₁ + n * L.ω₂) / 2 ∉ L.lattice :=
    (half_mem_lattice_iff_even L m n).not.2 h
  have root (u : ℂ) (hu : u ∉ L.lattice) (h2 : u + u ∈ L.lattice) :
      4 * ℘[L] u ^ 3 - L.g₂ * ℘[L] u - L.g₃ = 0 := by
    have := L.derivWeierstrassP_sq u hu
    rw [(derivWeierstrassP_eq_zero_iff L hu).2 h2, zero_pow two_ne_zero] at this
    exact this.symm
  have distinct (u v : ℂ) (hu : u ∉ L.lattice) (hv : v ∉ L.lattice) (hp : u + v ∉ L.lattice)
      (hm : u - v ∉ L.lattice) : ℘[L] u ≠ ℘[L] v := by
    intro h
    have := sigma_add_mul_sigma_sub hu hv
    rw [h, sub_self, zero_mul] at this
    rcases mul_eq_zero.1 this with h' | h'
    · exact hp (sigma_eq_zero_iff.1 h')
    · exact hm (sigma_eq_zero_iff.1 h')
  set u := L.ω₁ / 2 with hu
  set v := L.ω₂ / 2 with hv
  set w := (L.ω₁ + L.ω₂) / 2 with hw
  have nu : u ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have nv : v ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have nw : w ∉ L.lattice := by simpa [hw] using half 1 1 (by decide)
  have n1 : u + v ∉ L.lattice := by
    have e : u + v = ((1 : ℤ) * L.ω₁ + (1 : ℤ) * L.ω₂) / 2 := by rw [hu, hv]; push_cast; ring
    rw [e]; exact half 1 1 (by decide)
  have n2 : u - v ∉ L.lattice := by
    have e : u - v = ((1 : ℤ) * L.ω₁ + (-1 : ℤ) * L.ω₂) / 2 := by rw [hu, hv]; push_cast; ring
    rw [e]; exact half 1 (-1) (by decide)
  have n3 : u + w ∉ L.lattice := by
    have e : u + w = ((2 : ℤ) * L.ω₁ + (1 : ℤ) * L.ω₂) / 2 := by rw [hu, hw]; push_cast; ring
    rw [e]; exact half 2 1 (by decide)
  have n4 : u - w ∉ L.lattice := by
    have e : u - w = ((0 : ℤ) * L.ω₁ + (-1 : ℤ) * L.ω₂) / 2 := by rw [hu, hw]; push_cast; ring
    rw [e]; exact half 0 (-1) (by decide)
  have n5 : v + w ∉ L.lattice := by
    have e : v + w = ((1 : ℤ) * L.ω₁ + (2 : ℤ) * L.ω₂) / 2 := by rw [hv, hw]; push_cast; ring
    rw [e]; exact half 1 2 (by decide)
  have n6 : v - w ∉ L.lattice := by
    have e : v - w = ((-1 : ℤ) * L.ω₁ + (0 : ℤ) * L.ω₂) / 2 := by rw [hv, hw]; push_cast; ring
    rw [e]; exact half (-1) 0 (by decide)
  have r1 := root u nu (by rw [hu, add_halves]; exact L.ω₁_mem_lattice)
  have r2 := root v nv (by rw [hv, add_halves]; exact L.ω₂_mem_lattice)
  have r3 := root w nw (by
    rw [hw, add_halves]; exact add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
  have d12 := distinct u v nu nv n1 n2
  have d13 := distinct u w nu nw n3 n4
  have d23 := distinct v w nv nw n5 n6
  set e1 := ℘[L] u
  set e2 := ℘[L] v
  set e3 := ℘[L] w
  have h12 : 4 * (e1 ^ 2 + e1 * e2 + e2 ^ 2) = L.g₂ :=
    mul_left_cancel₀ (sub_ne_zero.2 d12) (by linear_combination r1 - r2)
  have h13 : 4 * (e1 ^ 2 + e1 * e3 + e3 ^ 2) = L.g₂ :=
    mul_left_cancel₀ (sub_ne_zero.2 d13) (by linear_combination r1 - r3)
  have hsum : e3 = -e1 - e2 := by
    have : (e2 - e3) * (4 * (e1 + e2 + e3)) = (e2 - e3) * 0 := by linear_combination h12 - h13
    have h := mul_left_cancel₀ (sub_ne_zero.2 d23) this
    linear_combination h / 4
  have hg3 : L.g₃ = 4 * e1 ^ 3 - L.g₂ * e1 := by linear_combination -r1
  have disc : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 =
      16 * ((e1 - e2) * (e1 - e3) * (e2 - e3)) ^ 2 := by
    rw [hg3, ← h12, hsum]
    ring
  rw [disc]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.2 d12) (sub_ne_zero.2 d13)) (sub_ne_zero.2 d23)))

/-- For τ in the upper half plane and w ≠ 0 some period lattice has the invariants
g₂ = w⁴E₄(τ)/12 and g₃ = w⁶E₆(τ)/216. The proof uses the lattice (2π/w)(ℤτ + ℤ). -/
lemma exists_g₂_g₃_eq_pow_mul_eisenstein (τ : ℍ) {w : ℂ} (hw : w ≠ 0) :
    ∃ L : PeriodPair, g₂ L = w ^ 4 * E₄ τ / 12 ∧ g₃ L = w ^ 6 * E₆ τ / 216 := by
  set c : ℂ := 2 * π / w with hc
  have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hw
  have h_indep : LinearIndependent ℝ ![c * (τ : ℂ), c] := by
    refine LinearIndependent.pair_iff.2 fun s t h ↦ ?_
    have h' : (s : ℂ) * τ + t = 0 := by
      refine mul_left_cancel₀ hc0 ?_
      rw [real_smul, real_smul] at h
      linear_combination h
    have hs : s = 0 := by
      have := congrArg Complex.im h'
      simpa [mul_im, τ.im_pos.ne'] using this
    refine ⟨hs, ?_⟩
    rw [hs, ofReal_zero, zero_mul, zero_add] at h'
    exact_mod_cast h'
  let L : PeriodPair := ⟨c * τ, c, h_indep⟩
  have h_enum (p : ℤ × ℤ) :
      (L.latticeEquivProd.symm.toEquiv p : ℂ) = c * (p.1 * τ + p.2) := by
    show (L.latticeEquivProd.symm p : ℂ) = _
    rw [latticeEquiv_symm_apply]
    show (p.1 : ℂ) * (c * τ) + p.2 * c = _
    ring
  have hw2 : 2 * (π : ℂ) / c = w := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hc]
    field_simp
  exact ⟨L, by rw [g₂_eq_eisenstein h_enum, hw2], by rw [g₃_eq_eisenstein h_enum, hw2]⟩

/-- A holomorphic function on the upper half plane that is invariant under `SL₂(ℤ)` and tends to
infinity at the cusp takes every value: its range is open and closed. -/
lemma surjective_of_levelOne_invariant (h : ℍ → ℂ)
    (h_hol : DifferentiableOn ℂ (h ∘ ofComplex) {z : ℂ | 0 < z.im})
    (h_inv : ∀ (γ : SL(2, ℤ)) (τ : ℍ), h (γ • τ) = h τ)
    (h_lim : Tendsto (fun τ ↦ ‖h τ‖) atImInfty atTop) : Function.Surjective h := by
  have h_cont : Continuous h := by
    have e : h = fun τ : ℍ ↦ (h ∘ ofComplex) (τ : ℂ) := funext fun τ ↦ by
      simp [ofComplex_apply]
    rw [e]
    exact h_hol.continuousOn.comp_continuous continuous_coe fun τ ↦ τ.im_pos
  have large (M : ℝ) : ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → M < ‖h τ‖ :=
    (atImInfty_mem _).1 (h_lim.eventually_gt_atTop M)
  have h_range : range h = (h ∘ ofComplex) '' {z : ℂ | 0 < z.im} := by
    ext c
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨τ, τ.im_pos, by simp [ofComplex_apply]⟩
    · rintro ⟨z, -, rfl⟩
      exact ⟨ofComplex z, rfl⟩
  have h_open : IsOpen (range h) := by
    rcases AnalyticOnNhd.is_constant_or_isOpen (h_hol.analyticOnNhd isOpen_upperHalfPlaneSet)
      (convex_halfSpace_im_gt 0).isPreconnected with ⟨w, hw⟩ | hopen
    · obtain ⟨A, hA⟩ := large ‖w‖
      have hpos : 0 < (Complex.I * (max A 1 : ℝ)).im := by simp [lt_max_iff]
      have h1 : h ⟨_, hpos⟩ = w := by
        have := hw (Complex.I * (max A 1 : ℝ)) hpos
        rwa [Function.comp_apply, ofComplex_apply_of_im_pos hpos] at this
      have h2 := hA ⟨_, hpos⟩ (by
        show A ≤ (Complex.I * (max A 1 : ℝ)).im
        simp [le_max_iff])
      rw [h1] at h2
      exact absurd h2 (lt_irrefl _)
    · rw [h_range]
      exact hopen _ Subset.rfl isOpen_upperHalfPlaneSet
  have h_closed : IsClosed (range h) := by
    refine isClosed_of_closure_subset fun c hc ↦ ?_
    obtain ⟨A, hA⟩ := large (‖c‖ + 1)
    have hK : IsClosed (h '' ModularGroup.truncatedFundamentalDomain A) :=
      ((ModularGroup.isCompact_truncatedFundamentalDomain A).image h_cont).isClosed
    have sub : range h ∩ Metric.ball c 1 ⊆ h '' ModularGroup.truncatedFundamentalDomain A := by
      rintro _ ⟨⟨τ, rfl⟩, hb⟩
      obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
      refine ⟨γ • τ, ⟨hγ, ?_⟩, h_inv γ τ⟩
      by_contra hlt
      have h1 := hA (γ • τ) (le_of_lt (not_le.1 hlt))
      rw [h_inv] at h1
      have h2 : ‖h τ - c‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hb
      have h3 := norm_le_norm_add_norm_sub' (h τ) c
      linarith
    have hc' : c ∈ closure (range h ∩ Metric.ball c 1) := by
      refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.1 hc (t ∩ Metric.ball c 1)
        (inter_mem ht (Metric.ball_mem_nhds c one_pos))
      exact ⟨y, hy.1, hy', hy.2⟩
    exact image_subset_range _ _ (closure_minimal sub hK hc')
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨h_closed, h_open⟩ (range_nonempty h))

/-- For a weight 12 form `g` with constant term `1`, the function `g / Δ` takes every value. -/
lemma surjective_div_discriminant (g : ModularForm 𝒮ℒ 12) (h_lim : Tendsto g atImInfty (𝓝 1)) :
    Function.Surjective fun τ ↦ g τ / discriminant τ := by
  refine surjective_of_levelOne_invariant _ ?_ (fun γ τ ↦ ?_) ?_
  · have hg : DifferentiableOn ℂ (g ∘ ofComplex) {z : ℂ | 0 < z.im} :=
      UpperHalfPlane.mdifferentiable_iff.1 g.holo'
    have hD : DifferentiableOn ℂ (discriminant ∘ ofComplex) {z : ℂ | 0 < z.im} :=
      UpperHalfPlane.mdifferentiable_iff.1 CuspForm.discriminant.holo'
    exact hg.div hD fun z _ ↦ discriminant_ne_zero _
  · have hg := SlashInvariantForm.slash_action_eqn'' g
      (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩ τ
    have hD := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant
      (γ := Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩ τ
    change discriminant (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) = _ * discriminant τ at hD
    show g (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) /
      discriminant (Matrix.SpecialLinearGroup.mapGL ℝ γ • τ) = _
    rw [hg, hD, mul_div_mul_left _ _ (zpow_ne_zero _ (denom_ne_zero _ _))]
  · have h0 : Tendsto (fun τ ↦ discriminant τ / g τ) atImInfty (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Tendsto.div (discriminant_isZeroAtImInfty : Tendsto discriminant atImInfty (𝓝 0))
          h_lim one_ne_zero
        rwa [zero_div] at this
      · filter_upwards [h_lim.eventually_ne one_ne_zero] with τ hτ
        exact div_ne_zero (discriminant_ne_zero τ) hτ
    refine tendsto_norm_atTop_iff_cobounded.2 ?_
    exact (tendsto_inv₀_nhdsNE_zero.comp h0).congr fun τ ↦ by simp [inv_div]

/-- A modular form `g` of weight 12 for the full modular group that tends to 1 at the cusp `i∞`
has a zero in the upper half plane. -/
lemma exists_eq_zero_of_weight_twelve_of_tendsto_one (g : ModularForm 𝒮ℒ 12)
    (h_lim : Filter.Tendsto g atImInfty (nhds 1)) : ∃ τ : ℍ, g τ = 0 := by
  obtain ⟨τ, h⟩ := surjective_div_discriminant g h_lim 0
  exact ⟨τ, (div_eq_zero_iff.1 h).resolve_right (discriminant_ne_zero τ)⟩

/-- The Eisenstein series E₄ tends to 1 at the cusp i∞. -/
lemma tendsto_E₄_atImInfty : Filter.Tendsto E₄ atImInfty (nhds 1) :=
  EisensteinSeries.tendsto_E_atImInfty (k := 4) (by norm_num) (by decide)

/-- If a³ − 27b² ≠ 0 and E₄(τ)³·(a³ − 27b²) = (12a)³·Δ(τ) at a point τ of the upper half plane,
then some period lattice has g₂ = a and g₃ = b. -/
lemma exists_lattice_of_E₄_cube_mul_eq {a b : ℂ} {τ : ℍ} (h_ne : a ^ 3 - 27 * b ^ 2 ≠ 0)
    (h_disc : E₄ τ ^ 3 * (a ^ 3 - 27 * b ^ 2) = (12 * a) ^ 3 * discriminant τ) :
    ∃ L : PeriodPair, g₂ L = a ∧ g₃ L = b := by
  -- find `μ` with `μ² α = a`, `μ³ β = b`
  set α : ℂ := E₄ τ / 12 with hα
  set β : ℂ := E₆ τ / 216 with hβ
  have hΔ : α ^ 3 - 27 * β ^ 2 = discriminant τ := by
    rw [hα, hβ, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ0 : α ^ 3 - 27 * β ^ 2 ≠ 0 := hΔ ▸ discriminant_ne_zero τ
  have cross : a ^ 3 * β ^ 2 = α ^ 3 * b ^ 2 := by
    have h : α ^ 3 * (a ^ 3 - 27 * b ^ 2) = a ^ 3 * (α ^ 3 - 27 * β ^ 2) := by
      rw [hΔ, hα]
      linear_combination h_disc / 1728
    linear_combination h / 27
  obtain ⟨μ, hμ, h2, h3⟩ : ∃ μ : ℂ, μ ≠ 0 ∧ μ ^ 2 * α = a ∧ μ ^ 3 * β = b := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h ↦ h_ne (by rw [ha, h]; ring)
      have hα0 : α = 0 := by
        rw [ha, zero_pow three_ne_zero, zero_mul] at cross
        exact pow_eq_zero_iff three_ne_zero |>.1
          ((mul_eq_zero.1 cross.symm).resolve_right (pow_ne_zero 2 hb))
      have hβ0 : β ≠ 0 := fun h ↦ hΔ0 (by rw [hα0, h]; ring)
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (b / β) (n := 3) (by norm_num)
      refine ⟨μ, fun h ↦ ?_, by rw [hα0, ha, mul_zero], by rw [hμ, div_mul_cancel₀ _ hβ0]⟩
      rw [h, zero_pow three_ne_zero] at hμ
      exact div_ne_zero hb hβ0 hμ.symm
    by_cases hb : b = 0
    · have hβ0 : β = 0 := by
        rw [hb, zero_pow two_ne_zero, mul_zero] at cross
        exact pow_eq_zero_iff two_ne_zero |>.1
          ((mul_eq_zero.1 cross).resolve_left (pow_ne_zero 3 ha))
      have hα0 : α ≠ 0 := fun h ↦ hΔ0 (by rw [hβ0, h]; ring)
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (a / α) (n := 2) (by norm_num)
      refine ⟨μ, fun h ↦ ?_, by rw [hμ, div_mul_cancel₀ _ hα0], by rw [hβ0, hb, mul_zero]⟩
      rw [h, zero_pow two_ne_zero] at hμ
      exact div_ne_zero ha hα0 hμ.symm
    have hα0 : α ≠ 0 := fun h ↦ by
      rw [h, zero_pow three_ne_zero, zero_mul] at cross
      have hβ0 : β = 0 := pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 cross).resolve_left (pow_ne_zero 3 ha))
      exact hΔ0 (by rw [h, hβ0]; ring)
    have hβ0 : β ≠ 0 := fun h ↦ by
      rw [h, zero_pow two_ne_zero, mul_zero] at cross
      exact mul_ne_zero (pow_ne_zero 3 hα0) (pow_ne_zero 2 hb) cross.symm
    refine ⟨b * α / (a * β), div_ne_zero (mul_ne_zero hb hα0) (mul_ne_zero ha hβ0), ?_, ?_⟩
    · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 (mul_ne_zero ha hβ0))]
      linear_combination -cross
    · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 (mul_ne_zero ha hβ0))]
      linear_combination -(b * β * cross)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq μ (n := 2) (by norm_num)
  have hw0 : w ≠ 0 := fun h ↦ hμ (by rw [← hw, h, zero_pow two_ne_zero])
  obtain ⟨L, e2, e3⟩ := exists_g₂_g₃_eq_pow_mul_eisenstein τ hw0
  refine ⟨L, ?_, ?_⟩
  · rw [e2, show w ^ 4 = (w ^ 2) ^ 2 by ring, hw, ← h2, hα]
    ring
  · rw [e3, show w ^ 6 = (w ^ 2) ^ 3 by ring, hw, ← h3, hβ]
    ring

/-- For complex numbers a, b with a³ − 27b² ≠ 0 there is a period lattice L with Weierstrass
invariants g₂(L) = a and g₃(L) = b.
This is the existence part of the uniformisation theorem for elliptic curves over ℂ. -/
lemma exists_lattice_of_g₂_g₃ {a b : ℂ} (h_ne : a ^ 3 - 27 * b ^ 2 ≠ 0) :
    ∃ L : PeriodPair, g₂ L = a ∧ g₃ L = b := by
  let g : ModularForm 𝒮ℒ 12 := E₄.pow 3
  have g_apply (τ : ℍ) : g τ = E₄ τ ^ 3 := by simp [g, (coe_pow)]
  have lim : Tendsto g atImInfty (𝓝 1) := by
    simpa [funext g_apply] using tendsto_E₄_atImInfty.pow 3
  obtain ⟨τ, h⟩ := surjective_div_discriminant g lim ((12 * a) ^ 3 / (a ^ 3 - 27 * b ^ 2))
  refine exists_lattice_of_E₄_cube_mul_eq (τ := τ) h_ne ?_
  change g τ / discriminant τ = _ at h
  rw [g_apply, div_eq_div_iff (discriminant_ne_zero τ) h_ne] at h
  exact h

end New

end LatticeInvariants

end
