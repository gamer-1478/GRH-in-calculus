import Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion

/-!
# Primes `≡ 1` modulo `M ^ k` with logarithm in a prescribed window

For `4 ∣ M` and fixed `A`, for large `W` there is a prime `p ≡ 1 (mod M^k)` with `log p ∈ [U, U+W]`,
uniformly in `1 < k`, `M^k ≤ W^A`, `W ≤ U ≤ W^A` (`New.exists_prime_modEq_one_log_mem`).

Model: Newman's contour method written for the *tail* of a nonnegative Dirichlet series.
* Characters mod `M^k` with square `1` come from the fixed modulus `M^2` (every unit `≡ 1 (M²)` is a
  square), so the zero-free region of `Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion` gives a disc
  about `1`, uniform in `k`, on which `F(z) = (1 - z ∑_χ L'/L(1+z)) / φ(q)` is `≤ 2`.
* The coefficients `a_n = Λ(n) [n ≡ 1 (q)]` are `≥ 0`; `F(z)/z = ∑ a_n n^{-1-z}`.
* If the window has no prime `≡ 1`, then `a_n ≤ b_n := Λ(n)[n not prime]` there, whose series
  converges at `3/4`. On the circle `|z| = 1/X` the tail `F - zP` times `exp(-(2 - Uz - X(1+Xz)²/4))`
  is `≤ 3U`, while at `z = 0` it has size `e^{X/4-2}/φ(q)`: Cauchy's estimate is violated.

Sources: D. J. Newman, *Analytic Number Theory*, GTM 177 (1998), Ch. VII (Newman's proof of PNT;
from memory); Montgomery–Vaughan, *Multiplicative Number Theory I* (2007), Cor. 11.19.
-/

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory LSeries Finset Real
  Topology vonMangoldt Chebyshev Polynomial ZMod MulChar

namespace New

/-! ### A lower bound for Euler's totient -/

section TotientBound

/-- A set `S` of integers `≥ 2` satisfies `∏_{p ∈ S} (1 - 1/p) ≥ 1/(1 + #S)`: removing the largest
element `b ≥ #S + 1` multiplies by `(1 - 1/b) ≥ m/(m+1)`. -/
lemma prod_one_sub_inv_ge (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (1 : ℚ) / (1 + #S) ≤ ∏ p ∈ S, (1 - (p : ℚ)⁻¹) := by
  induction S using Finset.induction_on_max with
  | h0 => simp
  | step b S hb ih =>
    have hbS : b ∉ S := fun h ↦ (hb b h).false
    have hS' : ∀ p ∈ S, 2 ≤ p := fun p hp ↦ hS p (mem_insert_of_mem hp)
    have hb2 : 2 ≤ b := hS b (mem_insert_self b S)
    -- `S ⊆ [2, b - 1]`, so `#S ≤ b - 2`
    have hcard : #S + 2 ≤ b := by
      have hsub : S ⊆ Finset.Icc 2 (b - 1) := fun p hp ↦ by
        simp only [mem_Icc]
        exact ⟨hS' p hp, by have := hb p hp; omega⟩
      have := card_le_card hsub
      simp at this
      omega
    rw [prod_insert hbS, card_insert_of_notMem hbS]
    have hb0 : (0 : ℚ) < b := by positivity
    have h1 : (1 : ℚ) / (1 + (#S + 1 : ℕ)) ≤ (1 - (b : ℚ)⁻¹) * (1 / (1 + #S)) := by
      have hc : ((#S : ℚ) + 2) ≤ b := by exact_mod_cast hcard
      push_cast
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left (ih hS')
      (sub_nonneg.2 (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ b)))))

/-- `n ≤ φ(n) (2 log n + 1)`: `φ(n)/n ≥ 1/(1+j)` with `j` the number of prime factors, and
`2^j ≤ n` gives `j ≤ log n / log 2 ≤ 2 log n`. -/
lemma le_totient_mul_log {n : ℕ} (hn : 0 < n) : n ≤ φ n * (2 * Real.log n + 1) := by
  set j : ℕ := #n.primeFactors
  have two_pow_le : 2 ^ j ≤ n :=
    (Finset.pow_card_le_prod _ _ 2 fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le).trans
      (Nat.le_of_dvd hn n.prod_primeFactors_dvd)
  have hj : (j : ℝ) ≤ 2 * Real.log n := by
    have h1 : (j : ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast two_pow_le)
    nlinarith [Real.log_two_gt_d9, Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn),
      (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h_prod : (1 : ℚ) / (1 + j) ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    prod_one_sub_inv_ge _ fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  have h_rat : (n : ℚ) ≤ φ n * (1 + j) := by
    rw [Nat.totient_eq_mul_prod_factors, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) ((div_le_iff₀ (by positivity)).1 h_prod)
  have : (n : ℝ) ≤ φ n * (1 + j) := by exact_mod_cast h_rat
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith

end TotientBound

/-! ### Characters of square `1` modulo `M^k` factor through `M^2` -/

section SquareClass

/-- In `ZMod (M^k)` with `4 ∣ M` and `2 ≤ k`, every `u ≡ 1 (mod M^2)` is a square: with
`u = 1 + 4y` (`y` nilpotent, since `M²/4` is a multiple of `M`'s square) solve `c² + c = y` and put
`u = (1 + 2c)²`. -/
lemma exists_sq_eq_of_sub_one_mem {M k : ℕ} [NeZero M] (hM : 4 ∣ M) (hk : 2 ≤ k)
    {u : ZMod (M ^ k)} (hu : ∃ t : ZMod (M ^ k), u = 1 + (M : ZMod (M ^ k)) ^ 2 * t) :
    ∃ v : ZMod (M ^ k), u = v ^ 2 := by
  sorry -- Hensel for `X² + X - y` over the nilpotent ideal `(M)`; (`existsUnique_nilpotent_sub_and_aeval_eq_zero`)

lemma factorsThrough_sq_of_sq_eq_one {M k : ℕ} [NeZero M] (hM : 4 ∣ M) (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ (M ^ k)} (hχ : χ ^ 2 = 1) : χ.FactorsThrough (M ^ 2) := by
  refine (χ.factorsThrough_iff_ker_unitsMap (pow_dvd_pow M hk)).mpr fun u hu ↦ ?_
  -- `u ∈ ker` means `u ≡ 1 (mod M²)`; then `u = v²` and `χ u = χ(v)² = 1`
  sorry -- `exists_sq_eq_of_sub_one_mem` on the unit `u`, then `χ (v^2) = (χ ^ 2) v = 1`

/-- For `4 ∣ M`, `2 ≤ k`, `χ² = 1` mod `M^k` there is `χ₀` mod `M²` with `regularL χ = regularL χ₀`:
`M^k` and `M²` have the same prime factors, so the Euler factors agree. -/
lemma exists_regularL_eq_of_sq_eq_one {M k : ℕ} [NeZero M] (hM : 4 ∣ M) (hk : 2 ≤ k)
    {χ : DirichletCharacter ℂ (M ^ k)} (hχ : χ ^ 2 = 1) :
    ∃ χ₀ : DirichletCharacter ℂ (M ^ 2), regularL χ = regularL χ₀ := by
  obtain ⟨h_dvd, χ₀, hχ₀⟩ := factorsThrough_sq_of_sq_eq_one hM hk hχ
  refine ⟨χ₀, funext fun z ↦ ?_⟩
  sorry -- `LFunction_changeLevel`, equal `primeFactors`, empty Euler correction; principal case via `LFunctionTrivChar₁`

/-- **Uniform zero-free disc about `1`.** For `4 ∣ M` and `A` fixed, for large `X`: for every `k > 1`,
every character `χ` mod `M^k` with `M^k ≤ X^A` and every `|s - 1| ≤ 1/X`, `entireL χ s ≠ 0` and
`|(entireL χ)'/(entireL χ) (s)| ≤ X`. No exceptional zero occurs: real characters are those of the
fixed modulus `M²`, whose `|regularL|` has a fixed positive lower bound near `1`. -/
lemma eventually_norm_logDeriv_entireL_le_near_one (A : ℕ) {M : ℕ} [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ X : ℝ in atTop, ∀ k : ℕ, 1 < k → ∀ (χ : DirichletCharacter ℂ (M ^ k)) (s : ℂ),
      (M : ℝ) ^ k ≤ X ^ A → ‖s - 1‖ ≤ X⁻¹ → entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ X := by
  -- apply the zero-free region with `l = (A+1) log X`, so `e^l = X^{A+1}`
  have h_log : Tendsto (fun X : ℝ ↦ ((A + 1 : ℕ) : ℝ) * Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by positivity)
  have h_inv : Tendsto (fun X : ℝ ↦ 1 / (((A + 1 : ℕ) : ℝ) * Real.log X)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_log
  have h_small : (fun X : ℝ ↦ 2 * (((A + 1 : ℕ) : ℝ) * Real.log X) ^ 25) =o[atTop] id := by
    simpa only [mul_pow, ← mul_assoc] using
      (Real.isLittleO_pow_log_id_atTop (n := 25)).const_mul_left (2 * ((A + 1 : ℕ) : ℝ) ^ 25)
  filter_upwards [h_log.eventually_ge_atTop (10 ^ 10), h_small.eventuallyLE, eventually_ge_atTop 2,
    h_inv.eventually (eventually_all.2 fun χ₀ : DirichletCharacter ℂ (M ^ 2) ↦
      eventually_le_norm_regularL χ₀)] with X hl h_pow hX h_near k hk χ s hq hs
  sorry -- as in the plan: `l := (A+1) log X`; verify `1 - 1/l^25 ≤ re s`, `‖s‖ ≤ e^l`, `M^k ≤ e^l`,
        -- feed `norm_logDeriv_entireL_le` with `h_not_small` from `exists_regularL_eq_of_sq_eq_one`

end SquareClass

/-! ### The Dirichlet series on the class `1` mod `q` -/

section ResidueSeries

/-- For `0 < re z` the series of `Λ` on the class `1` mod `q` at `1 + z` is
`(1 - z ∑_χ (entireL χ)'/(entireL χ)(1+z)) / (φ(q) z)`: orthogonality of characters, the pole
`1/z` coming from `χ = 1`. -/
lemma hasSum_residueClass_one (q : ℕ) [NeZero q] {z : ℂ} (hz : 0 < z.re) :
    LSeriesHasSum (fun n : ℕ ↦ residueClass (1 : ZMod q) n) (1 + z)
      ((1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient / z) := by
  have h_re : 1 < (1 + z).re := by simpa using hz
  have h_coeff : (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) =
      (q.totient : ℂ)⁻¹ • ∑ χ : DirichletCharacter ℂ q, fun n : ℕ ↦ χ n * vonMangoldt n := by
    ext n; simp [residueClass_apply]
  have h_value : (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient /
      z = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        ((if χ = 1 then 1 else 0) / (1 + z - 1) - logDeriv (entireL χ) (1 + z)) := by
    simp [ite_div]
    field_simp [ne_zero_of_re_pos hz]
  rw [h_coeff, h_value]
  exact (LSeriesHasSum.sum fun χ _ ↦ LSeriesHasSum_mul_vonMangoldt χ h_re).smul _

/-- `‖F‖ ≤ 2` for `F = (1 - z ∑_χ c_χ)/φ(q)` when each `‖z c_χ‖ ≤ 1` (there are `φ(q)` characters). -/
lemma norm_one_sub_mul_sum_div_totient_le {q : ℕ} [NeZero q] {z : ℂ}
    {c : DirichletCharacter ℂ q → ℂ} (hc : ∀ χ : DirichletCharacter ℂ q, ‖z * c χ‖ ≤ 1) :
    ‖(1 - z * ∑ χ : DirichletCharacter ℂ q, c χ) / q.totient‖ ≤ 2 := by
  have h_pos : 1 ≤ (q.totient : ℝ) := mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have h_sum : ∑ χ : DirichletCharacter ℂ q, ‖z * c χ‖ ≤ q.totient := by
    calc _ ≤ ∑ _χ : DirichletCharacter ℂ q, (1 : ℝ) := sum_le_sum fun χ _ ↦ hc χ
      _ = q.totient := by simp [← card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith), ← Finset.mul_sum]
  calc ‖1 - ∑ χ : DirichletCharacter ℂ q, z * c χ‖ ≤ ‖(1 : ℂ)‖ + ∑ χ, ‖z * c χ‖ := by
        rw [Finset.mul_sum]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ ≤ 2 * q.totient := by simp; linarith

/-- Moving the `n`-th term of a series from `1 + z` to the real point `1 + σ` costs at most `e^E`
if `log n (σ - re z) ≤ E`. -/
lemma norm_term_le_exp_mul (a : ℕ → ℂ) {z : ℂ} (σ E : ℝ) {n : ℕ}
    (h_le : Real.log n * (σ - z.re) ≤ E) :
    ‖term a (1 + z) n‖ ≤ Real.exp E * ‖term a (1 + σ) n‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have h_eq : ‖term a (1 + z) n‖ = Real.exp (Real.log n * (σ - z.re)) * ‖term a (1 + σ) n‖ := by
    simp [hn, ↓cpow_add, cpow_def, norm_exp, field, mul_sub, Real.exp_sub, ← natCast_log]
  rw [h_eq]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h_le) (norm_nonneg _)

/-- `Λ` supported off the primes has an absolutely convergent series at `3/4`: `ψ - θ = O(√x)`. -/
lemma summable_vonMangoldt_not_prime : Summable fun n : ℕ ↦
    ‖term (fun m : ℕ ↦ ((if m.Prime then 0 else vonMangoldt m : ℝ) : ℂ)) (1 + -4⁻¹) n‖ := by
  have h_bigO : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n, if m.Prime then 0 else vonMangoldt m) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (2⁻¹ : ℝ) := by
    simpa [Function.comp_def, psi_sub_theta_eq_sum_not_prime, sum_filter, Real.sqrt_eq_rpow,
      ← Finset.Icc_add_one_left_eq_Ioc] using isBigO_psi_sub_theta_sqrt.natCast_atTop
  exact (LSeriesSummable_of_sum_norm_bigO_and_nonneg h_bigO
    (fun m ↦ by split_ifs <;> simp [vonMangoldt_nonneg]) (by simp) (by norm_num)).norm

end ResidueSeries

/-! ### Newman's circle estimate -/

section Circle

variable {a : ℕ → ℝ} {b : ℕ → ℂ} {F : ℂ → ℂ} {X U C : ℝ}

/-- On `|z| = 1/X` the real part of the exponent `2 - Uz - X(1+Xz)²/4` is at least `2 - (U + t) re z`
for some `t ∈ [0, X²]`: the quadratic term acts as a shift of the cut `U` by `t`. -/
lemma exists_shift_le_re_exponent (U : ℝ) {X : ℝ} (hX : 0 < X) {z : ℂ} (hz : ‖z‖ = X⁻¹) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ X ^ 2 ∧
      2 - (U + t) * z.re ≤ (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re := by
  refine ⟨X ^ 2 / 2 * (1 + X * z.re), ?_⟩
  obtain ⟨h_lo, h_hi⟩ : -1 ≤ X * z.re ∧ X * z.re ≤ 1 := by
    rw [← abs_le, abs_mul, abs_of_pos hX]
    calc X * |z.re| ≤ X * ‖z‖ := by gcongr; exact z.abs_re_le_norm
      _ = 1 := by rw [hz, mul_inv_cancel₀ hX.ne']
  have h_im : X ^ 2 * z.im ^ 2 = 1 - (X * z.re) ^ 2 := by
    rw [← z.sq_norm_sub_sq_re, hz]; field_simp
  have h_exponent : (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re =
      2 - U * z.re - X / 4 * ((1 + X * z.re) ^ 2 - X ^ 2 * z.im ^ 2) := by simp [sq]; ring
  refine ⟨mul_nonneg (by positivity) (by linarith), by nlinarith, le_of_eq ?_⟩
  linear_combination -h_exponent - X / 4 * h_im

/-- **Majorant bound for a block of the series.** Let `a ≥ 0` have series `F z / z` at `1 + z`
(`0 < re z`), `‖F‖ ≤ 2` on `‖z‖ ≤ 1/X`, and `b` have absolute sum `C ≤ X` at `3/4`, `200 ≤ X`,
`X² ≤ U`. If on a set `s` of indices the terms of `a` at `1 + z` are `≤ e^E` times those of `a` at
`1 + 1/U` plus those of `b` at `3/4`, the partial sum over `s` has norm `≤ 3 U e^E`. -/
lemma norm_le_of_term_le_majorant (ha : ∀ n : ℕ, 0 ≤ a n)
    (h_series : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z))
    (hF : ∀ z : ℂ, ‖z‖ ≤ X⁻¹ → ‖F z‖ ≤ 2) (hC : HasSum (fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖) C)
    (hCX : C ≤ X) (hX : 200 ≤ X) (hU : X ^ 2 ≤ U) {z S : ℂ} {E : ℝ} {s : Set ℕ}
    (hS : HasSum (fun n : s ↦ term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n) S)
    (h_le : ∀ n ∈ s, ‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤
      rexp E * (‖term (fun n : ℕ ↦ (a n : ℂ)) (1 + (U⁻¹ : ℝ)) n‖ + ‖term b (1 + -4⁻¹) n‖)) :
    ‖S‖ ≤ rexp E * (3 * U) := by
  sorry -- the series of `a` at `1 + 1/U` is `U F(1/U) ≤ 2U` (nonnegative terms); add `C ≤ X ≤ U`;
        -- `HasSum.norm_le_of_bounded` against the majorant

/-- **The circle bound.** With `a ≥ 0` as above, and `‖a n‖ ≤ ‖b n‖` for `log n ∈ [U, U + X²]`, on
`‖z‖ = 1/X`: `‖F z - z ∑_{n < e^U} a_n n^{-1-z}‖ ≤ e^E · 3U`, `E = re (2 - Uz - X(1+Xz)²/4)`. -/
lemma norm_sub_mul_sum_term_le (ha : ∀ n : ℕ, 0 ≤ a n)
    (h_series : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (fun n : ℕ ↦ (a n : ℂ)) (1 + z) (F z / z))
    (hF : ∀ z : ℂ, ‖z‖ ≤ X⁻¹ → ‖F z‖ ≤ 2) (hC : HasSum (fun n : ℕ ↦ ‖term b (1 + -4⁻¹) n‖) C)
    (hCX : C ≤ X) (hX : 200 ≤ X) (hU : X ^ 2 ≤ U)
    (h_window : ∀ n : ℕ, Real.log n ∈ Set.Icc U (U + X ^ 2) → ‖(a n : ℂ)‖ ≤ ‖b n‖) {z : ℂ}
    (hz : ‖z‖ = X⁻¹) :
    ‖F z - z * ∑ n ∈ .range ⌈rexp U⌉₊, term (fun n : ℕ ↦ (a n : ℂ)) (1 + z) n‖ ≤
      rexp (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2 : ℂ).re * (3 * U) := by
  sorry -- two cases: `re z ≤ 1/U` (then `E ≥ 0`: bound `F` by `2` and the finite sum by
        -- `norm_le_of_term_le_majorant`), and `re z ≥ 1/U` (then `F - zP = z · tail`, split the tail into the
        -- window `[U, U+X²]` (compare with `b`, `norm_term_le_exp_mul`) and `log n ≥ U + t` (shift lemma))

/-- `F(z) - z P(z)` is analytic on a disc where no `entireL χ (1 + z)` vanishes. -/
lemma analyticOnNhd_sub_mul_sum_term (q : ℕ) [NeZero q] (N : ℕ) {r : ℝ}
    (h_ne : ∀ z : ℂ, ‖z‖ ≤ r → ∀ χ : DirichletCharacter ℂ q, entireL χ (1 + z) ≠ 0) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦
      (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient -
        z * ∑ n ∈ .range N, term (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) (1 + z) n)
      (Metric.closedBall 0 r) := by
  intro z hz
  have hz_ne (χ : DirichletCharacter ℂ q) : entireL χ (1 + z) ≠ 0 := h_ne z (by simpa using hz) χ
  have h_term (i : ℕ) : AnalyticAt ℂ
      (fun s : ℂ ↦ term (fun n : ℕ ↦ (residueClass (1 : ZMod q) n : ℂ)) s i) (1 + z) :=
    Differentiable.analyticAt (fun s ↦ (hasDerivAt_term _ i s).differentiableAt) _
  fun_prop (disch := simp_all) [logDeriv]

end Circle

/-! ### The theorem -/

/-- For `4 ∣ M` and `A` fixed, for all large `W` there is a prime `p ≡ 1 (mod M^k)` with
`U ≤ log p ≤ U + W`, whenever `1 < k`, `M^k ≤ W^A`, `W ≤ U ≤ W^A`. -/
theorem exists_prime_modEq_one_log_mem (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → (M : ℝ) ^ k ≤ W ^ A → ∀ U : ℝ, U ∈ Set.Icc W (W ^ A) →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  -- Write `W = X²`, `q = M^k`. `F(z)/z` is the series of `Λ` on the class `1 (q)` at `1 + z`, `P` its
  -- part with `n < e^U`. A window free of primes `≡ 1` makes `G = (F - zP)/exp(2 - Uz - X(1+Xz)²/4)`
  -- at most `3U` on `|z| = 1/X`; but `|G(0)| = e^{X/4-2}/φ(q)` is larger. Cauchy's estimate fails.
  let b (n : ℕ) : ℂ := ↑(if n.Prime then 0 else vonMangoldt n : ℝ)
  obtain ⟨C, hC⟩ : Summable fun n ↦ ‖term b (1 + -4⁻¹) n‖ := summable_vonMangoldt_not_prime
  rw [← Real.comap_sqrt_atTop, eventually_comap]
  filter_upwards [eventually_norm_logDeriv_entireL_le_near_one (2 * A) hM,
    (tendsto_exp_mul_div_rpow_atTop ↑(4 * A) 4⁻¹ (by simp)).eventually_gt_atTop (.exp 2 * 3),
    eventually_ge_atTop 200, eventually_ge_atTop C, eventually_gt_atTop 0] with
    X h_free h_exp hX200 hXC hX W hW k hk hq U ⟨hWU, hU⟩
  obtain rfl : W = X ^ 2 := by rw [← hW, Real.sq_sqrt (Real.sqrt_pos.1 (hX.trans_eq hW.symm)).le]
  set q : ℕ := M ^ k
  let a (n : ℕ) : ℂ := residueClass (1 : ZMod q) n
  let F (z : ℂ) : ℂ :=
    (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient
  have h_series (z : ℂ) (hz : 0 < z.re) : LSeriesHasSum a (1 + z) (F z / z) :=
    hasSum_residueClass_one q hz
  by_contra h_none
  sorry -- bound `G` on the circle by `3U` (`norm_sub_mul_sum_term_le`, the window `a_n ≤ b_n`), get
        -- `‖G 0‖ ≤ 3U` by `norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`, and compare with
        -- `e^{X/4 - 2}/φ(q) > 3U` since `φ(q) ≤ q ≤ X^{2A}`, `U ≤ X^{2A}`, `e^{X/4}/X^{4A} → ∞`

end New
