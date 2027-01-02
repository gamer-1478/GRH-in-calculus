import Lib.Base

/-!
# Symmetry of zeros: `L(s, χ) = 0 ⇒ L(1 − s, χ⁻¹) = 0`

Model: the completed function `Λ(s, ψ)` of a primitive character is the Mellin transform of a theta
series (`∫₀^∞ θ(t) t^{s/2} dt/t`), so `t ↦ 1/t` gives `Λ(1 − s, ψ⁻¹) ∝ Λ(s, ψ)` with a nonzero
constant; zeros of `L` are zeros of `Λ` unless the Gamma factor vanishes. (That Mellin/`t ↦ 1/t`
derivation is carried out in `Lib.Analytic.DirichletTheta`, which imports this file, so here the
proportionality is taken from Mathlib's `completedLFunction_one_sub`.)

The part of the file that is pure bookkeeping is done with explicit objects:
* Euler factors `1 − χ(p) p^{-s}` of a prime are compared by absolute value, `|p^{-s}| = p^{-Re s}`;
* a character mod `N` is the pull-back of its primitive part, with the same parity.

Sources: Davenport, *Multiplicative Number Theory*, §9 and §12; Montgomery–Vaughan, *MNT I*, §10.1
(not re-opened; cited from memory).
-/

open Complex DirichletCharacter CharZero

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
/-- At a coprime prime `p`, the value `χ(p)` lies on the unit circle. -/
lemma New.norm_apply_prime_eq_one {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) : ‖χ p‖ = 1 := by
  have hu : IsUnit (p : ZMod N) := (ZMod.isUnit_prime_iff_not_dvd hp).2 hpN
  have h_mul : χ p * χ⁻¹ p = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu]
  have h1 : ‖χ p‖ ≤ 1 := χ.norm_le_one _
  have h2 : ‖χ⁻¹ p‖ ≤ 1 := χ⁻¹.norm_le_one _
  have h3 : ‖χ p‖ * ‖χ⁻¹ p‖ = 1 := by rw [← norm_mul, h_mul, norm_one]
  nlinarith [norm_nonneg (χ p), norm_nonneg (χ⁻¹ p)]

omit [NeZero N] in
/-- For `Re s ≠ 0` no Euler factor `1 − χ(p) p^{-s}` vanishes: a vanishing factor would force
`p^{-Re s} = |χ(p)|⁻¹ = 1` (or `χ(p) = 0`, where the factor is `1`). -/
lemma New.prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h_re : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - χ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p hp_mem h_factor ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have h_one : χ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h_factor).symm
  by_cases hpN : p ∣ N
  · have : χ p = 0 := by
      exact MulChar.map_nonunit _ (by rwa [ZMod.isUnit_prime_iff_not_dvd hp, not_not])
    simp [this] at h_one
  · have h_norm : (p : ℝ) ^ (-s.re) = 1 := by
      have := congrArg norm h_one
      rwa [norm_mul, New.norm_apply_prime_eq_one χ hp hpN, one_mul, norm_one,
        Complex.norm_natCast_cpow_of_pos hp.pos, neg_re] at this
    have h_zero : -s.re = 0 := by
      rw [← Real.rpow_zero (p : ℝ)] at h_norm
      exact (Real.rpow_right_inj (mod_cast hp.pos) (mod_cast hp.ne_one)).1 h_norm
    exact h_re (neg_eq_zero.1 h_zero)

/-- Every character mod `N` is the pull-back of a primitive character of its conductor. -/
lemma New.exists_isPrimitive_changeLevel_eq :
    ∃ (M : ℕ) (hM : M ∣ N) (ψ : DirichletCharacter ℂ M),
      NeZero M ∧ IsPrimitive ψ ∧ changeLevel hM ψ = χ :=
  ⟨χ.conductor, χ.conductor_dvd_level, χ.primitiveCharacter, ⟨χ.conductor_ne_zero⟩,
    χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩

/-- Pull-back along `M ∣ L` keeps the parity `ψ(−1)`, and the Gamma factor depends only on parity. -/
lemma New.gammaFactor_changeLevel {M L : ℕ} (hM : M ∣ L) (ψ : DirichletCharacter ℂ M) (s : ℂ) :
    (changeLevel hM ψ).gammaFactor s = ψ.gammaFactor s := by
  have h : changeLevel hM ψ (-1) = ψ (-1) := by
    simpa [hM] using ψ.changeLevel_eq_cast_of_dvd hM (-1)
  have he : (changeLevel hM ψ).Even ↔ ψ.Even := by
    simp only [DirichletCharacter.Even, h]
  unfold gammaFactor
  by_cases hψ : ψ.Even
  · rw [if_pos (he.2 hψ), if_pos hψ]
  · rw [if_neg (mt he.1 hψ), if_neg hψ]

/-- **Reflection of zeros of the completed function.** For primitive `ψ`, the functional equation
`Λ(1 − s, ψ⁻¹) = (nonzero constant) · Λ(s, ψ)` makes a zero of `Λ(·, ψ)` at `s` a zero of
`Λ(·, ψ⁻¹)` at `1 − s`. -/
lemma New.completedLFunction_one_sub_eq_zero {M : ℕ} [NeZero M] {ψ : DirichletCharacter ℂ M}
    (hψ : IsPrimitive ψ) {s : ℂ} (h : completedLFunction ψ s = 0) :
    completedLFunction ψ⁻¹ (1 - s) = 0 := by
  have hψ' : IsPrimitive ψ⁻¹ := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  simp [hψ'.completedLFunction_one_sub, h]

/-- **Symmetry of the zeros.** If `L(s, χ) = 0`, `Re s ≠ 0`, `s ≠ 1`, then either the Gamma factor
vanishes at `s` (Mathlib then sets `L`'s trivial zeros there), or `L(1 − s, χ⁻¹) = 0`. The character
need not be primitive; multiplicities are not compared. -/
lemma New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero (s : ℂ) (h_re : s.re ≠ 0)
    (h_ne_one : s ≠ 1) (hs : χ.LFunction s = 0) :
    χ.gammaFactor s = 0 ∨ LFunction χ⁻¹ (1 - s) = 0 := by
  obtain ⟨M, hM, ψ, _, hψ, rfl⟩ := New.exists_isPrimitive_changeLevel_eq χ
  have hs0 : s ≠ 0 := fun h ↦ h_re (by simp [h])
  -- strip the Euler factors at the primes of `N` that are not primes of `M`
  have hL : LFunction ψ s = 0 := by
    have h_prod := New.prod_euler_factor_ne_zero ψ (M := N) h_re
    rw [LFunction_changeLevel hM ψ (.inr h_ne_one)] at hs
    exact (mul_eq_zero.1 hs).resolve_right h_prod
  by_cases hγ : ψ.gammaFactor s = 0
  · exact .inl (by rwa [New.gammaFactor_changeLevel])
  · refine .inr ?_
    have hΛ : completedLFunction ψ s = 0 := by
      rw [LFunction_eq_completed_div_gammaFactor ψ s (.inl hs0)] at hL
      exact (div_eq_zero_iff.1 hL).resolve_right hγ
    have hΛ' := New.completedLFunction_one_sub_eq_zero hψ hΛ
    have hL' : LFunction ψ⁻¹ (1 - s) = 0 := by
      rw [LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - s)
        (.inl (sub_ne_zero.2 h_ne_one.symm)), hΛ', zero_div]
    rw [← map_inv, LFunction_changeLevel hM ψ⁻¹ (.inr (by simpa using hs0)), hL', zero_mul]
