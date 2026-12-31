import New.Reduction.OneSidedBound

/-!
# From non-vanishing in `Re s > 1/2` to zeros on the critical line (theta-function model)

Model. The symmetry `s ↦ 1 - s` is the Mellin transform of the theta series
`θ_χ(t) = ∑_{n ∈ ℤ} χ(n) nᵃ e^{-π n² t / N}` (`a = 0, 1` the parity of `χ`) under `t ↦ 1/t`
(Poisson summation, `thetaChi_inv`). `Γℝ(s) = ∫₀^∞ tˢ⁄²⁻¹ e^{-π t} dt` is the Mellin kernel
(`gammaR_eq_integral`). A zero of `L(·, χ)` in the strip gives a zero of `L(·, χ̄)` at `1 - s`
(`reflect_zero`), and the non-vanishing for `Re > 1/2` applied to both bounds `Re s` from both
sides (`re_eq_half_of_both_le`).
-/

open Complex DirichletCharacter MeasureTheory Real

namespace New

/-- The theta series of a Dirichlet character of parity `a ∈ {0,1}` (`χ(-1) = (-1)ᵃ`),
`θ(t) = ∑_{n ∈ ℤ} χ(n) nᵃ exp(-π n² t / N)`, an explicit Gaussian lattice sum. -/
def thetaChi {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ℕ) (t : ℝ) : ℂ :=
  ∑' n : ℤ, χ (n : ZMod N) * (n : ℂ) ^ a * Complex.exp (-(π : ℂ) * n ^ 2 * t / N)

/-- Poisson summation for the Gaussian: the transformation `t ↦ 1/t` of `θ_χ`, with the Gauss sum
`τ(χ)` of the character (primitive case; `Θ_{χ̄}` is the theta series of the conjugate). -/
lemma thetaChi_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (a : ℕ)
    {t : ℝ} (ht : 0 < t) :
    thetaChi χ a (1 / t) =
      (gaussSum χ (ZMod.stdAddChar) / (Complex.I ^ a * Real.sqrt N)) * (t : ℂ) ^ ((1 : ℂ) / 2 + a) *
        thetaChi χ⁻¹ a t := by
  -- Poisson summation `∑ f(n) = ∑ f̂(n)` for `f(x) = x^a e^{-π x² t/N}` twisted by `χ` mod `N`
  sorry

/-- The Gamma factor as a Mellin transform of the Gaussian, for `0 < Re s`:
`Γℝ(s) = π^{-s/2} Γ(s/2) = ∫₀^∞ t^{s/2 - 1} e^{-π t} dt`. -/
lemma gammaR_eq_integral {s : ℂ} (hs : 0 < s.re) :
    Gammaℝ s = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) * Complex.exp (-(π : ℂ) * t) := by
  -- substitute `u = π t` in the Euler integral for `Γ(s/2)`
  sorry

/-- For `0 < Re s` the Mellin kernel `Γℝ(s)` does not vanish. -/
lemma gammaR_ne_zero {s : ℂ} (hs : 0 < s.re) : Gammaℝ s ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos hs

/-- **Reflection.** A zero of `L(·, χ)` in `0 < Re s`, `s ≠ 1`, gives a zero of `L(·, χ̄)` at `1 - s`.
This is the Mellin transform of `thetaChi_inv`: `Λ(s, χ) = ε Λ(1 - s, χ̄)` with `Λ = Γℝ · L` (the
imprimitive case is handled by the finite Euler factors, as in Mathlib's `gammaFactor` form). -/
lemma reflect_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hre : 0 < s.re)
    (hs : s ≠ 1) (h : LFunction χ s = 0) : LFunction χ⁻¹ (1 - s) = 0 := by
  have hγ : χ.gammaFactor s ≠ 0 := by
    simpa [gammaFactor] using gammaR_ne_zero (s := s + 0) (by simpa using hre)
  exact (gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero χ s hre.ne' hs h).resolve_left hγ

/-- Elementary real-variable step: two bounds `x ≤ 1/2` and `1 - x ≤ 1/2` force `x = 1/2`. -/
lemma re_eq_half_of_both_le {x : ℝ} (h₁ : x ≤ 1 / 2) (h₂ : 1 - x ≤ 1 / 2) : x = 1 / 2 := by
  linarith

variable (h : DirichletLNonvanishingRightOfHalf)
include h

/-- Non-vanishing for `Re > 1/2` bounds the real part of every zero from above. -/
lemma re_le_half_of_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1)
    (hz : LFunction χ s = 0) : s.re ≤ 1 / 2 :=
  le_of_not_gt fun hlt ↦ h N χ s hlt (.inr hs) hz

/-- Zeros of `L(s, χ)` in `0 < Re s < 1` have `Re s = 1/2`: bound `Re s` above directly, and
`1 - Re s` above through the reflected zero. -/
lemma zeros_on_line : DirichletLZerosOnLine := by
  intro N _ χ s hpos _ hz
  have hs1 : s ≠ 1 := by rintro rfl; simp at hpos
  have hs0 : 1 - s ≠ 1 := by
    intro e; have : s = 0 := by linear_combination -e
    simp [this] at hpos
  have hz' := reflect_zero χ hpos hs1 hz
  have hb := re_le_half_of_zero h χ⁻¹ hs0 hz'
  rw [sub_re, one_re] at hb
  exact re_eq_half_of_both_le (re_le_half_of_zero h χ hs1 hz) hb

/-- The nontrivial zeros of `ζ`: `ζ = L(·, 1)` for the modulus-one character, so the same two
bounds apply, with `Γℝ` removing the trivial zeros `-2, -4, …`. -/
lemma zeta_zeros_on_line : RiemannZetaZerosOnLine := by
  intro s hz hnt hs1
  have hs0 : s ≠ 0 := by rintro rfl; simp at hz
  have hΓ : Gammaℝ s ≠ 0 := by
    intro hp
    obtain ⟨_ | n, rfl⟩ := Gammaℝ_eq_zero_iff.1 hp <;> exact hnt ⟨n, by push_cast; ring⟩ <;> simp_all
  have hc : completedRiemannZeta s = 0 := by
    simpa [riemannZeta_def_of_ne_zero hs0, hΓ] using hz
  have hz' : riemannZeta (1 - s) = 0 := by
    simp [riemannZeta_def_of_ne_zero (sub_ne_zero.2 hs1.symm), completedRiemannZeta_one_sub, hc]
  have hle (z : ℂ) (hz1 : z ≠ 1) (hzz : riemannZeta z = 0) : z.re ≤ 1 / 2 :=
    le_of_not_gt fun hlt ↦ h 1 1 z hlt (.inr hz1) (by simpa using hzz)
  have h2 : 1 - s.re ≤ 1 / 2 := by simpa using hle (1 - s) (by simpa using hs0) hz'
  exact re_eq_half_of_both_le (hle s hs1 hz) h2

end New
