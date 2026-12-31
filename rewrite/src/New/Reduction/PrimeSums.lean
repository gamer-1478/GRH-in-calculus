import New.Reduction.Data.Sizes

/-!
# Prime sums: main amount, expected value and total remainder (counting-function model)

Model. Residue classes mod `q` are the `ZMod q`-valued test `(n : ZMod q) = 1`; the weighted prime
count is the step function `psiK(u) = ∑_{n ≤ u} Λ_K(n)`; a prime sum `∑ Λ_K(n)(y/n - κ)₊` is the
area `∫_κ^y psiK(y/t) dt` under it (`sum_lambdaK_posPart_eq_integral`). Places are the finite group
`(ZMod q₁)ˣ`, counted through the reduction map to `(ZMod q₀)ˣ`: a place-sum is a fibre count
(`sum_aPlaces_eq_fibre_count`), and the character mean `lambdaKResidueClass_eq_charMean` of
`Zeros/PrimeError` converts class tests to averages over Dirichlet characters.

For admissible data `D` this file defines the main amount (`D.mainAmount`), the expected value
`s_main` (`D.mainPrimeSum`) and the total remainder `rem` (`D.totalRemainder`). It expresses the
total remainder through the remainders `R_q` of prime sums (`totalRemainder_eq`) and bounds `s_fin`,
`s_∞`, the direction amount and the main amount (`primeSum_le`, `jetSize_mem_Icc`,
`directionAmount_mem_Icc`, `le_mainAmount`). The modulus `q₀` is `P.q₀`.

Notions from other files:
* `lambdaKResidueClass d q n` is `Λ_K(n) = Λ(n) (1 - chiK d n)` if `n ≡ 1` modulo `q`, and `0`
  otherwise; `Λ` is the von Mangoldt function and `chiK d` is the Legendre symbol `(·/d)`.
* `primeRemainder d q z` is `R_q(z) = ∑_{n ≤ z} λ(n) (1 / n - 1 / z) - log z / φ(q) - c_q` with
  `λ = lambdaKResidueClass d q` and `c_q = (logDerivMean d q 1).re`. The function `logDerivMean d q`
  is `(∑_ψ (L'/L(quadTwist ψ d) - L'/L(ψ)) - 1) / φ(q)`, summed over the Dirichlet characters `ψ`
  modulo `q`, where `L = entireL` is the `L`-function made entire.
* `D.Φ = (ZMod q₁)ˣ` is the group of the `D.f` infinite places; `D.aPlaces` (`Φ_a`, the `a`-places) are those
  `≡ 1` modulo `q₀`, and `D.bPlaces` (`Φ_b`, the `b`-places) is a set of places `≡ -1` modulo `q₀`.
  The class of a place modulo `q₀` is its image under `P.placeClass`, and `-n τ` stands for
  `D.placeOfInt (-n) * τ`. The weight `κ = D.weight` is `b = a / x` on `Φ_b` and `a / x₁` elsewhere.
* `D.primeSum y τ` is `s_fin(y, τ) = ∑_{n ≤ a} Λ_K(n) max (y / n - κ(-n τ)) 0`.
  Positive parts are written `max (·) 0` throughout, as in `Data.primeSum`.
* `D.jetSize j` is `s_∞(j) = log j! + j log (M / Ω)` with `M = D.M` and `Ω = P.bigOmega D.towerExp`,
  and the direction amount `D.directionAmount` is `∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`.
-/

noncomputable section

open Real Finset MeasureTheory intervalIntegral

namespace New

/-! ### Positive parts as areas, prime sums as areas under a counting step function -/

/-- The positive part `u⁺` (Mathlib's `posPart`, used in `Zeros/PrimeError`) is `max u 0`. -/
lemma posPart_eq_max (u : ℝ) : u⁺ = max u 0 := by
  simp [posPart_def]

/-- `max (u - κ) 0 = ∫_κ^{max κ u} 1`. -/
lemma posPart_eq_intervalIntegral (u κ : ℝ) : max (u - κ) 0 = ∫ _t in κ..max κ u, (1 : ℝ) := by
  rcases le_total u κ with h | h
  · simp [max_eq_left h, max_eq_right (sub_nonpos.2 h)]
  · simp [max_eq_right h, max_eq_left (sub_nonneg.2 h)]

/-- Also, as the length of `{t ∈ (κ, y] : n t < y}`: `(y/n - κ)₊ = ∫_κ^y 1[t < y/n] dt` for `n ≥ 1`,
`κ ≤ y`. This is the pointwise identity behind the area formula. -/
lemma posPart_div_eq_integral_indicator {y κ : ℝ} (hκ : 0 < κ) (hκy : κ ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    max (y / n - κ) 0 = ∫ t in κ..y, (if t < y / n then (1 : ℝ) else 0) := by
  -- `y/n ≤ y`, so the indicator is `1` exactly on `(κ, y/n)` when `κ < y/n`, and `0` otherwise
  sorry

variable (d q : ℕ) [Fact d.Prime] in
/-- The counting step function `psiK(u) = ∑_{1 ≤ n ≤ u} Λ_K(n)` (weighted prime counting). -/
def psiK (u : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊u⌋₊, lambdaKResidueClass d q n

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

/-- **Area formula.** For `0 < κ ≤ y` and `A ≥ y / κ`, the prime sum
`∑_{n ≤ A} Λ_K(n) (y/n - κ)₊` is the area `∫_κ^y psiK(y/t) dt` under the counting step function. -/
lemma sum_lambdaK_posPart_eq_integral {y κ : ℝ} (hκ : 0 < κ) (hκy : κ ≤ y) {A : ℕ}
    (hA : y / κ ≤ A) :
    ∑ n ∈ Icc 1 A, lambdaKResidueClass d q n * max (y / n - κ) 0 = ∫ t in κ..y, psiK d q (y / t) := by
  -- swap the finite sum with the integral and use `posPart_div_eq_integral_indicator`;
  -- `∑_{n ≤ A} λ(n) 1[n ≤ y/t] = psiK(y/t)` since `y/t ≤ y/κ ≤ A`
  sorry

/-- The function `lambdaKResidueClass d q` is the restriction of `Λ_K = lambdaKResidueClass d 1`
to the integers `n ≡ 1` modulo `q`. -/
lemma lambdaKResidueClass_eq_ite (n : ℕ) :
    lambdaKResidueClass d q n = if (n : ZMod q) = 1 then lambdaKResidueClass d 1 n else 0 := by
  by_cases h : (n : ZMod q) = 1 <;> simp [lambdaKResidueClass, h, Subsingleton.elim (n : ZMod 1) 1]

/-- For `0 < z ≤ A` (`A` an integer), `∑_{n ≤ A, n ≡ 1 (q)} Λ_K(n) (A/n - A/z)₊ =
A (R_q(z) + log z / φ(q) + c_q)`: `R_q` is the scaled area of the counting step function. -/
lemma sum_lambdaKResidueClass_mul_posPart [NeZero q] (A : ℕ) {z : ℝ} (hz : 0 < z) (hzA : z ≤ A) :
    ∑ n ∈ Icc 1 A, lambdaKResidueClass d q n * max (A / n - A / z : ℝ) 0 =
      A * (primeRemainder d q z + log z / q.totient + (logDerivMean d q 1).re) := by
  have hA : (0 : ℝ) < A := hz.trans_le hzA
  have hsum := primeRemainder_eq_sum (d := d) (q := q) A hz hzA
  have : primeRemainder d q z + log z / q.totient + (logDerivMean d q 1).re =
      (∑ n ∈ Icc 1 A, lambdaKResidueClass d q n * max (A / n - A / z : ℝ) 0) / A := by
    simp only [posPart_eq_max] at hsum
    rw [hsum, ← sum_div]; ring
  rw [this]; field_simp

namespace Data

open Parameters

variable {P : Parameters} (D : Data P)

/-! ### Size facts, as comparisons of exponent vectors

The scales `u = (log x, log x₁, log b, log log b, log log x₁)` and the exponent vectors `Expo` are
those of `Data/Magnitudes`; a comparison `F ≤ G` is proved by an upper exponent for `F`, a lower
exponent for `G`, and the linear inequality `eval e < eval e'` on the cone of scales. -/

lemma constantBound_ge : (64 : ℝ) ≤ P.constantBound := by
  have hd : (64 : ℝ) < P.d := by exact_mod_cast P.sixty_four_lt_d
  have hv : (0 : ℝ) ≤ P.vacuumBoundConst := Nat.cast_nonneg _
  have hs : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold Parameters.constantBound
  linarith [abs_nonneg (chowlaSelbergConst P.d), (Nat.cast_nonneg P.q₀ : (0 : ℝ) ≤ P.q₀)]

/-- `log b ≥ 6·10¹⁵`: the scales increase `log x ≤ log x₁ ≤ log b`. -/
lemma logB_big : 6e15 ≤ D.logB := by
  linarith [D.logX_big, D.logX_le_logX₁, D.logX₁_le_logB, D.logX_pos, D.logX₁_pos]

lemma logX_le_logB : D.logX ≤ D.logB := by
  linarith [D.logX_le_logX₁, D.logX₁_le_logB, D.logX_pos, D.logX₁_pos]

lemma logX₁_le_logB_one : D.logX₁ ≤ D.logB := by
  linarith [D.logX₁_le_logB, D.logX₁_pos]

lemma x_pos : 0 < D.x := Real.exp_pos _
lemma x₁_pos : 0 < D.x₁ := Real.exp_pos _
lemma b_pos : 0 < D.b := Real.exp_pos _
lemma one_le_x : (1 : ℝ) ≤ D.x := Real.one_le_exp D.logX_pos.le
lemma one_le_x₁ : (1 : ℝ) ≤ D.x₁ := Real.one_le_exp D.logX₁_pos.le
lemma one_le_b : (1 : ℝ) ≤ D.b := Real.one_le_exp D.logB_pos.le

lemma three_lt_b : (3 : ℝ) < D.b := by
  have := Real.add_one_le_exp D.logB
  show 3 < Real.exp D.logB
  linarith [D.logB_big]

lemma two_lt_b : (2 : ℝ) < D.b := by linarith [D.three_lt_b]

lemma a_pos : (0 : ℝ) < D.a := by
  rw [cast_a]; exact mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma m_pos : (0 : ℝ) < D.m := by
  have := D.ten_thousand_le_m
  exact_mod_cast (by omega : 0 < D.m)

lemma f_pos : (0 : ℝ) < D.f := by exact_mod_cast Fintype.card_pos

lemma errorUnit_pos : 0 < D.errorUnit :=
  mul_pos (mul_pos D.f_pos D.a_pos) (pow_pos D.logB_pos 3)

lemma b_le_a : D.b ≤ D.a := by
  rw [cast_a]; exact le_mul_of_one_le_left D.b_pos.le D.one_le_x

lemma x_le_a : D.x ≤ D.a := by
  rw [cast_a]; exact le_mul_of_one_le_right D.x_pos.le D.one_le_b

lemma x₁_le_a : D.x₁ ≤ D.a :=
  (Real.exp_le_exp.2 D.logX₁_le_logB_one).trans D.b_le_a

lemma a_le_b_sq : (D.a : ℝ) ≤ D.b ^ 2 := by
  rw [cast_a, sq]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 D.logX_le_logB) D.b_pos.le

lemma weight_le_a (σ : D.Φ) : (D.weight σ : ℝ) ≤ D.a := (D.weight_le_b σ).trans D.b_le_a

lemma four_mul_logX₁_le_logB : 4 * D.logX₁ ≤ D.logB := by
  linarith [D.logX₁_le_logB, D.logX₁_pos]

/-- `4 / b² ≤ 1/2`, as `b > 3`. -/
lemma four_div_b_sq_le_half : 4 / D.b ^ 2 ≤ 2⁻¹ := by
  rw [div_le_iff₀ (pow_pos D.b_pos 2)]
  nlinarith [D.three_lt_b]

/-- `b⁻⁸ ≤ 1/2`, as `b ≥ 2`. -/
lemma inv_b_pow_eight_le_half : (D.b ^ 8)⁻¹ ≤ 2⁻¹ :=
  inv_anti₀ two_pos ((D.two_lt_b.le).trans (le_self_pow₀ D.one_le_b (by norm_num)))

/-- `log (1 + 2 b²) ≤ 3 log b`: `1 + 2 b² ≤ b³` for `b > 3`. -/
lemma log_one_add_two_mul_b_sq_le : Real.log (1 + 2 * D.b ^ 2) ≤ 3 * D.logB := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h : Real.exp (3 * D.logB) = D.b ^ 3 := by
    rw [show (3 : ℝ) * D.logB = ((3 : ℕ) : ℝ) * D.logB by norm_num, Real.exp_nat_mul] <;> rfl
  rw [h]
  nlinarith [D.three_lt_b, mul_nonneg (sq_nonneg D.b) (by linarith [D.three_lt_b] : 0 ≤ D.b - 3)]

/-- `x₁ ≤ N`: `log N ≥ m log b ≥ log b ≥ log x₁`. -/
lemma x₁_le_N : D.x₁ ≤ D.N := by
  have hN : (0 : ℝ) < D.N := Nat.cast_pos.2 D.N_prime.pos
  have hm : (1 : ℝ) ≤ D.m := by
    have := D.ten_thousand_le_m
    exact_mod_cast (by omega : 1 ≤ D.m)
  have h1 := mul_le_mul_of_nonneg_right hm D.logB_pos.le
  have h2 := D.log_N_mem_Icc.1
  calc D.x₁ = Real.exp D.logX₁ := rfl
    _ ≤ Real.exp (Real.log D.N) :=
        Real.exp_le_exp.2 (by linarith [D.logX₁_le_logB_one])
    _ = D.N := Real.exp_log hN

/-- Upper size of a positive real constant: `|c| ≤ e^k` gives `|c F| ≤ e^{k + e·u}`. -/
lemma UpperBy.const_mul {F : ℝ} {e : Expo} (c k : ℝ) (hc : |c| ≤ Real.exp k) (hF : D.UpperBy F e) :
    D.UpperBy (c * F) (Expo.const k + e) := by
  unfold UpperBy at *
  rw [eval_add, eval_const, Real.exp_add, abs_mul]
  exact mul_le_mul hc hF (abs_nonneg _) (Real.exp_pos _).le

lemma upperBy_logB : D.UpperBy D.logB Expo.cLB := by
  have h := upperBy_exp D (c := Real.log D.logB) (e := Expo.cLB) D.eval_cLB.symm
  rwa [Real.exp_log D.logB_pos] at h

lemma lowerBy_logB : D.LowerBy D.logB Expo.cLB := by
  have h := lowerBy_exp D (c := Real.log D.logB) (e := Expo.cLB) D.eval_cLB.symm
  rwa [Real.exp_log D.logB_pos] at h

lemma upperBy_x : D.UpperBy D.x Expo.cX := upperBy_exp D (c := D.logX) (e := Expo.cX) D.eval_cX.symm
lemma upperBy_x₁ : D.UpperBy D.x₁ Expo.cX₁ :=
  upperBy_exp D (c := D.logX₁) (e := Expo.cX₁) D.eval_cX₁.symm
lemma upperBy_b : D.UpperBy D.b Expo.cB := upperBy_exp D (c := D.logB) (e := Expo.cB) D.eval_cB.symm
lemma lowerBy_b : D.LowerBy D.b Expo.cB := lowerBy_exp D (c := D.logB) (e := Expo.cB) D.eval_cB.symm

/-- `x⁴ f a ≤ m k b ⌈places⌉`: the lower exponent `16.5 u₁ + u₃ - 2` of the right side beats the upper
exponent `16 u₁ + u₃ + ⅕ u₄ + c` of the left side, as `u₁ ≥ 100 u₄` and `u₄ ≥ 10¹² c`. -/
lemma x_pow_four_mul_f_mul_a_le :
    D.x ^ 4 * D.f * D.a ≤ D.m * D.k * (D.b * towerDeg D.towerExp) := by
  have hx := UpperBy.pow D (D.upperBy_x) 4
  have hf := (D.sandwich_f).2
  have ha := (D.sandwich_a).2
  have hm := (D.sandwich_m).1
  have hk := (D.sandwich_k).1
  have ht := (D.sandwich_towerDeg).1
  refine D.le_of_bounds (UpperBy.mul D (UpperBy.mul D hx hf) ha)
    (LowerBy.mul D (LowerBy.mul D hm hk) (LowerBy.mul D D.lowerBy_b ht)) ?_
  simp only [eval_add, eval_smul, eval_const, eval_cX, eval_cB, eval_cLB, Nat.cast_ofNat]
  linarith [D.constantBound_le, D.mul_log_logB_le_logX, D.logX_big, constantBound_ge (P := P)]

/-- The three error terms are below `f a log⁴ b`:
`x⁹⁹ + 4 f a log³ b + 2 b ≤ f a log⁴ b`. Upper exponent of the left side
`4 + 12 u₁ + 3.2 u₄ + c + u₃ + 2`, lower exponent of the right side `12 u₁ + u₃ + 4 u₄`. -/
lemma error_terms_le :
    D.x ^ 99 + 4 * D.errorUnit + 2 * D.b ≤ D.f * D.a * D.logB ^ 4 := by
  obtain ⟨EU, hEUdef⟩ : ∃ EU : Expo, EU = (((11 : ℝ) • Expo.cX + (1 / 5 : ℝ) • Expo.cLB +
      Expo.const P.constantBound) + (Expo.cB + Expo.cX)) + ((3 : ℕ) : ℝ) • Expo.cLB := ⟨_, rfl⟩
  have hEU : D.UpperBy (D.f * D.a * D.logB ^ 3) EU := by
    rw [hEUdef]
    exact UpperBy.mul D (UpperBy.mul D (D.sandwich_f).2 (D.sandwich_a).2)
      (UpperBy.pow D D.upperBy_logB 3)
  have h99 := UpperBy.pow D D.upperBy_x 99
  have h4 := UpperBy.const_mul D (4 : ℝ) 4 (by
    rw [abs_of_pos (by norm_num)]; linarith [Real.add_one_le_exp (4 : ℝ)]) hEU
  have h2 := UpperBy.const_mul D (2 : ℝ) 2 (by
    rw [abs_of_pos (by norm_num)]; linarith [Real.add_one_le_exp (2 : ℝ)]) D.upperBy_b
  -- bring the terms `x⁹⁹` and `2 b` to the exponent of `4 · errorUnit`
  have h99' := UpperBy.mono D h99 (e' := Expo.const 4 + EU) (by
    simp only [hEUdef, eval_add, eval_smul, eval_const, eval_cX, eval_cB, eval_cLB, Nat.cast_ofNat]
    linarith [D.constantBound_le, D.mul_log_logB_le_logX, D.logX_big, D.logX_le_logX₁,
      D.logX₁_le_logB, D.logX₁_pos, constantBound_ge (P := P)])
  have h2' := UpperBy.mono D h2 (e' := Expo.const 4 + EU) (by
    simp only [hEUdef, eval_add, eval_smul, eval_const, eval_cX, eval_cB, eval_cLB, Nat.cast_ofNat]
    linarith [D.constantBound_le, D.mul_log_logB_le_logX, D.logX_big, D.logX_le_logX₁,
      D.logX₁_le_logB, D.logX₁_pos, constantBound_ge (P := P)])
  have hsum := UpperBy.add D h99' h4
  have h2'' := UpperBy.mono D h2' (e' := (Expo.const 4 + EU) + Expo.const 1) (by
    simp only [eval_add, eval_const]; linarith)
  refine D.le_of_bounds (UpperBy.add D hsum h2'')
    (LowerBy.mul D (LowerBy.mul D (D.sandwich_f).1 (D.sandwich_a).1)
      (LowerBy.pow D D.lowerBy_logB 4)) ?_
  simp only [hEUdef, eval_add, eval_smul, eval_const, eval_cX, eval_cB, eval_cLB, Nat.cast_ofNat]
  linarith [D.constantBound_le, D.mul_log_logB_le_logX, D.logX_big, constantBound_ge (P := P)]

/-- `⌈x₁⌉ x₁ + log N ≤ b`: upper exponent `2 u₂ + 2` against `u₃`, as `u₃ ≥ 10⁶ u₂`. -/
lemma ceil_mul_x₁_add_log_N_le : (⌈D.x₁⌉₊ : ℝ) * D.x₁ + Real.log D.N ≤ D.b := by
  have h1 : D.UpperBy (1 : ℝ) Expo.cX₁ := by
    unfold UpperBy; rw [eval_cX₁, abs_one]; exact D.one_le_x₁
  have hceil : D.UpperBy (⌈D.x₁⌉₊ : ℝ) (Expo.cX₁ + Expo.const 1) :=
    UpperBy.of_le D (UpperBy.add D D.upperBy_x₁ h1) (by
      rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (add_pos D.x₁_pos one_pos).le]
      exact (Nat.ceil_lt_add_one D.x₁_pos.le).le)
  have hprod := UpperBy.mul D hceil D.upperBy_x₁
  have hN := UpperBy.mono D (D.sandwich_logN).2
    (e' := (Expo.cX₁ + Expo.const 1) + Expo.cX₁) (by
      simp only [eval_add, eval_smul, eval_const, eval_cX, eval_cX₁, eval_cLB]
      linarith [D.mul_log_logB_le_logX, D.logX_le_logX₁, D.logX_big, D.logX₁_pos,
        D.constantBound_le, constantBound_ge (P := P)])
  refine D.le_of_bounds (UpperBy.add D hprod hN) D.lowerBy_b ?_
  simp only [eval_add, eval_const, eval_cX₁, eval_cB]
  linarith [D.logX₁_le_logB, D.logX_big, D.logX_le_logX₁]

/-! ### The main amount, the expected value and the total remainder -/

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`: `m k` times the direction amount. -/
def mainAmount : ℝ := D.m * D.k * D.directionAmount

/-- Expected value `s_main = a (log a - mean_τ log κ(τ) + c₁)`. -/
def mainPrimeSum : ℝ :=
  D.a * (log D.a - (∑ τ : D.Φ, log (D.weight τ)) / D.f + (logDerivMean P.d 1 1).re)

/-- Total remainder `rem = ∑_{τ ∈ Φ_a} (s_fin(a, τ) - s_main)`. -/
def totalRemainder : ℝ := ∑ τ ∈ D.aPlaces, (D.primeSum D.a τ - D.mainPrimeSum)

/-- The weight as a real number: `κ = a / x` on `Φ_b` (it equals `b`) and `κ = a / x₁` elsewhere. -/
lemma cast_weight (σ : D.Φ) :
    (D.weight σ : ℝ) = if σ ∈ D.bPlaces then D.a / D.x else D.a / D.x₁ := by
  rw [weight_eq_ite]
  split_ifs
  · rw [cast_natB, cast_a, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  · rw [cast_offWeight]

/-! ### Counting places by residue class mod `q₀` -/

/-- `#Φ_a = q₁/q₀`: the kernel of the reduction `(ZMod q₁)ˣ → (ZMod q₀)ˣ`. -/
lemma card_aPlaces : #D.aPlaces = towerDeg D.towerExp :=
  P.card_placeClass_eq_one_eq_towerDeg D.towerExp (P.q₀.dvd_mul_right (towerDeg D.towerExp))

/-- `f = #Φ_a · φ(q₀)`: all places fall in the `φ(q₀)` residue classes with equal fibres. -/
lemma f_eq_card_aPlaces_mul : D.f = #D.aPlaces * P.q₀.totient := by
  rw [D.card_aPlaces]; exact P.numInfPlaces_E D.towerExp

lemma card_aPlaces_pos : (0 : ℝ) < #D.aPlaces := by
  rw [D.card_aPlaces]; exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)

/-- If `-n τ ∈ Φ_b` (class `-1` mod `q₀`), then `τ ∈ Φ_a` iff `n ≡ 1 (q₀)`: classes multiply, so
`class(τ) = class(-n)⁻¹ · (-1)`. -/
lemma mem_aPlaces_iff_of_mul_mem_bPlaces {n : ℕ} {τ : D.Φ}
    (hτ : D.placeOfInt (-n) * τ ∈ D.bPlaces) :
    τ ∈ D.aPlaces ↔ (n : ZMod P.q₀) = 1 := by
  have h_dvd : P.q₀ ∣ P.q₁ D.towerExp := P.q₀.dvd_mul_right (towerDeg D.towerExp)
  have hcl : P.placeClass h_dvd (D.placeOfInt (-n)) * P.placeClass h_dvd τ = -1 := by
    rw [← map_mul]; exact D.placeClass_of_mem_bPlaces _ hτ
  simp only [aPlaces, mem_filter_univ]
  constructor
  · intro h; rw [h, mul_one] at hcl
    simpa [placeClass_placeOfInt_eq_neg_one_iff] using hcl
  · intro h
    have : P.placeClass h_dvd (D.placeOfInt (-n)) = -1 := by simp [h]
    rw [this] at hcl; simpa using hcl

/-- Fibre count: as `τ` runs over `Φ_a`, `-n τ ∈ Φ_b` for exactly `#Φ_b` values of `τ` when
`n ≡ 1 (q₀)`, and for none otherwise (translation by `placeOfInt (-n)` is a bijection of `Φ`). -/
lemma card_filter_mem_bPlaces (n : ℕ) :
    #{τ ∈ D.aPlaces | D.placeOfInt (-n) * τ ∈ D.bPlaces} =
      if (n : ZMod P.q₀) = 1 then #D.bPlaces else 0 := by
  split_ifs with hn
  · apply Finset.card_bij (fun τ _ => D.placeOfInt (-n) * τ)
    · intro τ hτ; exact (mem_filter.1 hτ).2
    · intro a _ b _ h; exact mul_left_cancel h
    · intro σ hσ
      refine ⟨(D.placeOfInt (-n))⁻¹ * σ, ?_, by simp⟩
      rw [mem_filter]
      have : D.placeOfInt (-n) * ((D.placeOfInt (-n))⁻¹ * σ) ∈ D.bPlaces := by simpa using hσ
      exact ⟨(D.mem_aPlaces_iff_of_mul_mem_bPlaces this).2 hn, this⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro τ hτa hτb
    exact hn ((D.mem_aPlaces_iff_of_mul_mem_bPlaces hτb).1 hτa)

/-- One integer `n` summed over `Φ_a`: every place gets the weight-`a/x₁` term, and for
`n ≡ 1 (q₀)` each of the `#Φ_b` places `τ` with `-nτ ∈ Φ_b` gets the correction to weight `a/x`. -/
lemma sum_aPlaces_lambdaKResidueClass_mul_posPart (n : ℕ) :
    ∑ τ ∈ D.aPlaces,
        lambdaKResidueClass P.d 1 n * max (D.a / n - D.weight (D.placeOfInt (-n) * τ) : ℝ) 0
      =
      #D.aPlaces * (lambdaKResidueClass P.d 1 n * max (D.a / n - D.a / D.x₁ : ℝ) 0) +
        #D.bPlaces * (lambdaKResidueClass P.d P.q₀ n * max (D.a / n - D.a / D.x : ℝ) 0 -
          lambdaKResidueClass P.d P.q₀ n * max (D.a / n - D.a / D.x₁ : ℝ) 0) := by
  set u : ℝ := max (D.a / n - D.a / D.x₁ : ℝ) 0
  set v : ℝ := max (D.a / n - D.a / D.x : ℝ) 0
  have hterm (σ : D.Φ) :
      max (D.a / n - D.weight σ : ℝ) 0 = u + if σ ∈ D.bPlaces then v - u else 0 := by
    rw [cast_weight]; split_ifs <;> simp [u, v]
  simp_rw [← mul_sum, hterm, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter,
    card_filter_mem_bPlaces, lambdaKResidueClass_eq_ite (q := P.q₀)]
  split_ifs <;> ring

/-- Sum of the prime sums over `Φ_a` is `a` times remainders plus main terms. -/
lemma sum_aPlaces_primeSum :
    ∑ τ ∈ D.aPlaces, D.primeSum D.a τ =
      D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
          #D.aPlaces * primeRemainder P.d 1 D.x₁) +
        D.a * (#D.aPlaces * (D.logX₁ + (logDerivMean P.d 1 1).re) +
          #D.bPlaces * ((D.logX - D.logX₁) / P.q₀.totient)) := by
  simp only [primeSum]
  rw [sum_comm, sum_congr rfl fun n _ ↦ D.sum_aPlaces_lambdaKResidueClass_mul_posPart n]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_lambdaKResidueClass_mul_posPart (q := 1) D.a (Real.exp_pos D.logX₁) D.x₁_le_a,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) D.a (Real.exp_pos D.logX) D.x_le_a,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) D.a (Real.exp_pos D.logX₁) D.x₁_le_a,
    log_exp D.logX, log_exp D.logX₁, Nat.totient_one, Nat.cast_one]
  ring

/-- `∑_τ log κ(τ) = f (log a - log x₁) - #Φ_b log(x/x₁)`: weight `a/x` on `Φ_b`, `a/x₁` elsewhere. -/
lemma sum_log_weight :
    ∑ τ : D.Φ, log (D.weight τ) = D.f * (log D.a - D.logX₁) - #D.bPlaces * (D.logX - D.logX₁) := by
  have h (τ : D.Φ) : log (D.weight τ) =
      log D.a - D.logX₁ - if τ ∈ D.bPlaces then D.logX - D.logX₁ else 0 := by
    rw [cast_weight]; split_ifs <;> simp [log_div, D.a_pos.ne']
  simp [h, sum_sub_distrib, mul_sub]

/-- `#Φ_a · s_main` equals the main term of `sum_aPlaces_primeSum`. -/
lemma card_aPlaces_mul_mainPrimeSum :
    #D.aPlaces * D.mainPrimeSum =
      D.a * (#D.aPlaces * (D.logX₁ + (logDerivMean P.d 1 1).re) +
        #D.bPlaces * ((D.logX - D.logX₁) / P.q₀.totient)) := by
  have hf : (#D.aPlaces * P.q₀.totient : ℝ) ≠ 0 := by
    rw [← Nat.cast_mul, ← f_eq_card_aPlaces_mul]; exact D.f_pos.ne'
  rw [mainPrimeSum, sum_log_weight, f_eq_card_aPlaces_mul, Nat.cast_mul]
  field [left_ne_zero_of_mul hf, right_ne_zero_of_mul hf]

/-- Total remainder `= a (#Φ_b (R_{q₀}(x) - R_{q₀}(x₁)) + #Φ_a R₁(x₁))`. -/
lemma totalRemainder_eq :
    D.totalRemainder =
      D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
        #D.aPlaces * primeRemainder P.d 1 D.x₁) := by
  rw [totalRemainder, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_aPlaces_primeSum,
    card_aPlaces_mul_mainPrimeSum, add_sub_cancel_right]

/-! ### Size bounds: Mertens `∑ Λ(n)/n ≤ 2 log N` and factorial bounds -/

/-- Each term `Λ_K(n) max (y/n - κ(σ)) 0` is `≤ 2yΛ(n)/n` for `n ≤ x₁`, and vanishes for `n > x₁`
because `κ ≥ a/x₁ ≥ y/n`. -/
lemma lambdaKResidueClass_mul_posPart_le_ite {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (σ : D.Φ) {n : ℕ}
    (hn : 0 < n) :
    lambdaKResidueClass P.d 1 n * max (y / n - D.weight σ : ℝ) 0 ≤
      if n ∈ Ioc 0 ⌊D.x₁⌋₊ then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 := by
  split_ifs with hm
  · have hp : max (y / n - D.weight σ : ℝ) 0 ≤ y / n :=
      max_le (sub_le_self _ (Nat.cast_nonneg _)) (by positivity)
    calc _ ≤ 2 * ArithmeticFunction.vonMangoldt n * (y / n) :=
          mul_le_mul (lambdaKResidueClass_le_two_mul_vonMangoldt n) hp (le_max_right _ _)
            (by positivity)
      _ = 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by ring
  · have hxn : D.x₁ ≤ n := (Nat.lt_of_floor_lt (by simpa [hn] using hm)).le
    have hle : y / n ≤ D.weight σ :=
      (div_le_div_of_nonneg_left hya (by positivity : 0 < D.x₁) hxn).trans (D.weight_mem_Icc σ).1
    rw [max_eq_right (sub_nonpos.2 hle), mul_zero]

/-- `0 ≤ s_fin(y, τ) ≤ 4 y log x₁` (only `n ≤ x₁` count; Mertens). -/
lemma primeSum_le {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ≤ 4 * y * D.logX₁ := by
  have hlog : log ⌊D.x₁⌋₊ ≤ D.logX₁ :=
    (log_le_iff_le_exp (mod_cast Nat.floor_pos.2 D.one_le_x₁)).2
      (Nat.floor_le (exp_nonneg _))
  calc D.primeSum y τ
      ≤ ∑ n ∈ Icc 1 D.a, if n ∈ Ioc 0 ⌊D.x₁⌋₊
          then 2 * y * (ArithmeticFunction.vonMangoldt n / n) else 0 :=
        sum_le_sum fun n hn ↦ D.lambdaKResidueClass_mul_posPart_le_ite hy hya _ (mem_Icc.1 hn).1
    _ ≤ ∑ n ∈ Ioc 0 ⌊D.x₁⌋₊, 2 * y * (ArithmeticFunction.vonMangoldt n / n) := by
        rw [sum_ite_mem]
        exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun n _ _ ↦ by positivity
    _ ≤ 2 * y * (2 * D.logX₁) := by
        rw [← mul_sum]; gcongr
        exact (sum_vonMangoldt_div_le _).trans (by linarith)
    _ = 4 * y * D.logX₁ := by ring

lemma primeSum_mem_Icc {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ∈ Set.Icc 0 (y * D.logB) := by
  have hs : 4 * D.logX₁ ≤ D.logB := D.four_mul_logX₁_le_logB
  refine ⟨sum_nonneg fun n _ ↦
    mul_nonneg (lambdaKResidueClass_nonneg P.d 1 n) (le_max_right _ _), ?_⟩
  calc D.primeSum y τ ≤ 4 * y * D.logX₁ := D.primeSum_le hy hya τ
    _ ≤ y * D.logB := by nlinarith

/-- Jet size `s_∞(y) = log y! + y log(M/Ω)`: `log y! ≤ y log y ≤ 2 y log b` (`y ≤ a ≤ b²`), so
`20 y log b ≤ s_∞(y) ≤ 25 y log b`. -/
lemma jetSize_mem_Icc {y : ℕ} (hya : y ≤ D.a) :
    D.jetSize y ∈ Set.Icc (20 * y * D.logB) (25 * y * D.logB) := by
  have hfact : log y.factorial ≤ y * (2 * D.logB) := by
    calc log y.factorial ≤ log ((D.b ^ 2) ^ y) := by
          gcongr; grw [Nat.factorial_le_pow, Nat.cast_pow, hya, D.a_le_b_sq]
      _ = y * (2 * D.logB) := by simp
  obtain ⟨hl, hu⟩ : log (D.M / P.bigOmega D.towerExp) ∈ Set.Icc (20 * D.logB) (23 * D.logB) :=
    D.log_M_div_bigOmega_mem_Icc
  have h1 : y * (20 * D.logB) ≤ y * log (D.M / P.bigOmega D.towerExp) := by gcongr
  have h2 : y * log (D.M / P.bigOmega D.towerExp) ≤ y * (23 * D.logB) := by gcongr
  rw [jetSize]
  constructor <;> linarith [log_natCast_nonneg y.factorial]

lemma jetSize_sub_primeSum_mem_Icc (τ : D.Φ) :
    D.jetSize (D.weight τ) - D.primeSum (D.weight τ) τ ∈
      Set.Icc (D.weight τ * D.logB) (25 * D.weight τ * D.logB) := by
  have hκa : (D.weight τ : ℝ) ≤ D.a := D.weight_le_a τ
  obtain ⟨j1, j2⟩ := D.jetSize_mem_Icc (y := D.weight τ) (mod_cast hκa)
  obtain ⟨p1, p2⟩ := D.primeSum_mem_Icc (Nat.cast_nonneg (D.weight τ)) hκa τ
  constructor <;> linarith

/-- `b #Φ_a ≤ ∑_τ (s_∞ - s_fin) ≤ 25 f b log b`: lower bound from the `b`-places alone. -/
lemma directionAmount_mem_Icc :
    D.directionAmount ∈ Set.Icc (D.b * #D.aPlaces) (25 * D.f * D.b * D.logB) := by
  have hlog : 0 ≤ D.logB := D.logB_pos.le
  constructor
  · calc D.b * #D.aPlaces ≤ D.b * (#D.bPlaces * D.logB) := by
          grw [card_aPlaces, D.towerDeg_le_card_bPlaces_mul]
      _ = ∑ τ ∈ D.bPlaces, D.weight τ * D.logB := by
        simp +contextual [D.weight_eq, ← D.exp_logB, mul_left_comm]
      _ ≤ ∑ τ : D.Φ, D.weight τ * D.logB := sum_le_univ_sum_of_nonneg fun τ ↦ by positivity
      _ ≤ D.directionAmount := sum_le_sum fun τ _ ↦ (D.jetSize_sub_primeSum_mem_Icc τ).1
  · calc D.directionAmount ≤ ∑ τ : D.Φ, 25 * D.weight τ * D.logB :=
          sum_le_sum fun τ _ ↦ (D.jetSize_sub_primeSum_mem_Icc τ).2
      _ ≤ ∑ _τ : D.Φ, 25 * D.b * D.logB := by
          gcongr with τ; exact D.weight_le_b τ
      _ = 25 * D.f * D.b * D.logB := by simp [mul_assoc, mul_left_comm]

/-- `x⁴ f a ≤ m k · b · #Φ_a ≤ mainAmount`. -/
lemma le_mainAmount : D.x ^ 4 * D.f * D.a ≤ D.mainAmount := by
  calc D.x ^ 4 * D.f * D.a ≤ D.m * D.k * (D.b * towerDeg D.towerExp) :=
        D.x_pow_four_mul_f_mul_a_le
    _ ≤ D.mainAmount := by grw [mainAmount, ← D.card_aPlaces, D.directionAmount_mem_Icc.1]

lemma mainAmount_nonneg : 0 ≤ D.mainAmount := le_trans (by positivity) D.le_mainAmount

end Data

end New

end
