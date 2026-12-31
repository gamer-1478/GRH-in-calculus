import Mathlib
import New.Reduction.Data.FieldsAndPlaces
import New.Reduction.Zeros.PrimeError
import New.Derivatives.Vacuum.IntegralVacuum

/-!
# Admissible data (concrete model)

`New.Data P` is a tuple of numbers: three integer scales `x ≤ x₁ ≤ b` with their logarithms, ranks
`m, r`, the exponent `s`, a finite set `bPlaces ⊂ (ℤ/q₁)ˣ` of residue classes (sparse: no
`τ/σ ≡ ± ℓⁱ`, `ρ/σ ≡ ± ℓʲ` coincidences, a condition on integers mod `q₁`), weights `κ : (ℤ/q₁)ˣ → ℕ`,
two primes `p₀ ≠ p₁` and a prime `N` in congruence classes mod `q₂²`, an integer point `(a, b)` of
the ellipse `a² + d b² = 4 p₀ p₁` (the element `π_M` of `K`) and an element `π_N ∈ E ⊂ ℂ`, integral
over `ℤ`, with `|π_N|² = N`.

The size comparisons of `logLevelMin` are elementary real-variable estimates (`log` of products).
-/

noncomputable section

open Set Finset Polynomial
open Real (exp log)

/-- A bound for the constants depending on `q₀, d` only (sum of the vacuum constant, `2d+6`, `q₀`,
`|chowlaSelbergConst d|` and `∑_{w primitive q₀-th root} |log |Φ_{q₀}'(w)||`). -/
def New.Parameters.constantBound (P : New.Parameters) : ℝ :=
  P.vacuumBoundConst + (2 * P.d + 6) + (P.q₀ + |chowlaSelbergConst P.d| +
    ∑ w ∈ primitiveRoots P.q₀ ℂ,
      |log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖|)

/-- A set `T ⊂ (ℤ/q₁)ˣ` is sparse for the primes `≤ L`: for primes `ℓ ≤ L` and `0 < i < j < l₀ s`
no `σ, τ, ρ ∈ T` have `τ/σ ≡ ε ℓⁱ` and `ρ/σ ≡ ε' ℓʲ` (`ε, ε' = ±1`) modulo the `ℓ`-free part of `q₁`. -/
def New.Parameters.IsSparse (P : New.Parameters) (s L : ℕ) (T : Finset (P.Φ s)) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ℓ ≤ L → ∀ i j : ℕ, 0 < i → i < j → j < New.l₀ s →
    let φ : P.Φ s →* (ZMod (ordCompl[ℓ] (P.q₁ s)))ˣ := P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ)
    ¬∃ σ ∈ T, ∃ τ ∈ T, ∃ ρ ∈ T, ∃ ε ε' : ℤˣ,
      ((φ (τ / σ) : (ZMod (ordCompl[ℓ] (P.q₁ s)))ˣ) : ZMod _) = (ε : ℤ) * (ℓ : ZMod _) ^ i ∧
      ((φ (ρ / σ) : (ZMod (ordCompl[ℓ] (P.q₁ s)))ˣ) : ZMod _) = (ε' : ℤ) * (ℓ : ZMod _) ^ j

/-- `log N₋ = m · mean_τ log κ(τ) + (m-1) log(M rd_E/2π) - (15/2) log b`. The mean is the average
of `log κ` over the `φ(q₁)` places. -/
def New.Parameters.logLevelMin (P : New.Parameters) (s m : ℕ) (κ : P.Φ s → ℕ) (M : ℕ) (logB : ℝ) : ℝ :=
  m * ((∑ τ : P.Φ s, log (κ τ)) / Fintype.card (P.Φ s)) +
    (m - 1) * log (M * P.rootDisc s / (2 * Real.pi)) - 15 / 2 * logB

/-- The admissible data. The element `π_M ∈ K` is stored as the integer pair `(a, b)` with
`π_M = (a + b i √d)/2`, `a ≡ b (2)`, `a² + d b² = 4 p₀ p₁`; `π_N` is a complex number of `E`. -/
structure New.Data (P : New.Parameters) where
  natX : ℕ
  natX₁ : ℕ
  natB : ℕ
  logX : ℝ
  logX₁ : ℝ
  logB : ℝ
  exp_logX : exp logX = natX
  exp_logX₁ : exp logX₁ = natX₁
  exp_logB : exp logB = natB
  /-- `log log b ≥ 10¹² c`. -/
  constantBound_le : 1e12 * P.constantBound ≤ log logB
  /-- `(log b)^100 ≤ x`. -/
  mul_log_logB_le_logX : 100 * log logB ≤ logX
  /-- `x^(10⁶) ≤ x₁`. -/
  logX_le_logX₁ : 1e6 * logX ≤ logX₁
  /-- `x₁^(10⁶) ≤ b`. -/
  logX₁_le_logB : 1e6 * logX₁ ≤ logB
  /-- `(log x₁)^6 ≤ log b`. -/
  log_logX₁_le_log_logB : 6 * log logX₁ ≤ log logB
  m : ℕ
  r : ℕ
  towerExp : ℕ
  m_mem : (m : ℝ) ∈ Icc (exp (logX / 2)) (2 * exp (logX / 2))
  r_mem : (r : ℝ) ∈ Icc (exp (5 * logX)) (3 * exp (5 * logX))
  exists_m_eq_two_pow : ∃ e : ℕ, m = 2 ^ (e + 1) ∧ towerExp = (e + 1) * 22
  exists_r_eq_three_pow : ∃ e : ℕ, r = 3 ^ (e + 1)
  towerExp_le : (towerExp : ℝ) ≤ 32 * logX
  dvd_natB : P.q₁ towerExp * natX₁ ∣ natB
  /-- The `b`-places: classes `≡ -1 (mod q₀)` in `(ℤ/q₁)ˣ`. -/
  bPlaces : Finset (P.Φ towerExp)
  placeClass_of_mem_bPlaces : ∀ σ ∈ bPlaces,
    P.placeClass (P.q₀.dvd_mul_right (New.towerDeg towerExp)) σ = -1
  towerDeg_le_card_bPlaces_mul : (New.towerDeg towerExp : ℝ) ≤ bPlaces.card * logB
  sparse : P.IsSparse towerExp ((r + 1 - m) * (5 * r)) bPlaces
  weight : P.Φ towerExp → ℕ
  weight_eq (τ : P.Φ towerExp) : weight τ = if τ ∈ bPlaces then natB else natX * natB / natX₁
  levelPrime : Fin 2 → ℕ
  levelPrime_prime (i : Fin 2) : (levelPrime i).Prime
  levelPrime_modEq_one_q₂_sq (i : Fin 2) : levelPrime i ≡ 1 [MOD P.q₂ towerExp ^ 2]
  levelPrime_injective : Function.Injective levelPrime
  levelPrime_mem (i : Fin 2) : (levelPrime i : ℝ) ∈ Icc (exp logB ^ 10) (exp logB ^ 11)
  /-- `π_M = (piMBarA + piMBarB · i√d)/2` (an integer of `K`); norm form `a² + d b² = 4 p₀ p₁`. -/
  piMBarA : ℤ
  piMBarB : ℤ
  piMBar_parity : piMBarA ≡ piMBarB [ZMOD 2]
  piMBar_norm : piMBarA ^ 2 + P.d * piMBarB ^ 2 = 4 * (levelPrime 0 * levelPrime 1 : ℕ)
  N : ℕ
  N_prime : N.Prime
  N_modEq_one_q₂_sq : N ≡ 1 [MOD P.q₂ towerExp ^ 2]
  log_N_mem : log N ∈ Icc (P.logLevelMin towerExp m weight (levelPrime 0 * levelPrime 1) logB)
    (P.logLevelMin towerExp m weight (levelPrime 0 * levelPrime 1) logB + √logB)
  /-- `π_N ∈ E ⊂ ℂ`, an algebraic integer with `π_N · conj π_N = N`. -/
  piN : ℂ
  piN_mem : piN ∈ P.E towerExp
  piN_integral : IsIntegral ℤ piN
  piN_mul_star : piN * (starRingEnd ℂ) piN = N

namespace New.Data

variable {P : New.Parameters} (D : Data P)

abbrev x : ℝ := exp D.logX
abbrev x₁ : ℝ := exp D.logX₁
abbrev b : ℝ := exp D.logB

/-- The field `E = K(ζ) ⊂ ℂ`, as a type. -/
abbrev E : Type := ↥(P.E D.towerExp)

/-- The places: the group `(ℤ/q₁)ˣ`. -/
protected abbrev Φ : Type := P.Φ D.towerExp

abbrev q₁ : ℕ := P.q₁ D.towerExp

/-- The number of places `f = φ(q₁)`. -/
abbrev f : ℕ := Fintype.card D.Φ

protected abbrev cyclotomicConductor : ℕ := D.q₁ * P.d

abbrev rootDisc : ℝ := P.rootDisc D.towerExp

/-- `π_M ∈ ℂ`, and `π̄_M` its conjugate; `π_M · conj π_M = p₀ p₁`. -/
def piMBar : ℂ := ((D.piMBarA : ℂ) + D.piMBarB * (Complex.I * (Real.sqrt P.d : ℂ))) / 2

lemma piMBar_mul_star : D.piMBar * (starRingEnd ℂ) D.piMBar = (D.levelPrime 0 * D.levelPrime 1 : ℕ) := by
  have h : ((D.piMBarA ^ 2 + P.d * D.piMBarB ^ 2 : ℤ) : ℂ) = 4 * ((D.levelPrime 0 * D.levelPrime 1 : ℕ) : ℂ) := by
    exact_mod_cast D.piMBar_norm
  have hd : ((Real.sqrt P.d : ℝ) : ℂ) ^ 2 = P.d := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  unfold piMBar
  simp only [map_div₀, map_add, map_mul, map_neg, map_intCast, map_natCast, Complex.conj_ofReal,
    Complex.conj_I, map_ofNat]
  push_cast at h
  linear_combination (1/4 : ℂ) * h - ((D.piMBarB : ℂ) ^ 2 / 4) * ((Real.sqrt P.d : ℝ) : ℂ) ^ 2 * Complex.I_sq
    + ((D.piMBarB : ℂ) ^ 2 / 4) * hd

def k : ℕ := D.r + 1 - D.m
def t : ℕ := 5 * D.r
def halfGap : ℕ := D.r ^ 8
def gap : ℕ := 2 * D.halfGap
def reducedHalfGap : ℕ := D.halfGap - (D.t + 1) / 2
def a : ℕ := D.natX * D.natB
def offWeight : ℕ := D.a / D.natX₁
abbrev placeOfInt (j : ℤ) : D.Φ := P.placeOfInt D.towerExp j
def n (j : ℕ) : ℕ := D.k + j * (D.t + 1)
abbrev posRank (j : ℕ) : ℕ := D.k + j - 1

instance (j : Fin 2) : Fact (D.levelPrime j).Prime := ⟨D.levelPrime_prime j⟩

def M : ℕ := D.levelPrime 0 * D.levelPrime 1
instance : NeZero D.M := ⟨mul_ne_zero (D.levelPrime_prime 0).ne_zero (D.levelPrime_prime 1).ne_zero⟩

/-- The `a`-places: classes `≡ 1 (mod q₀)`. -/
def aPlaces : Finset D.Φ :=
  {τ : D.Φ | P.placeClass (P.q₀.dvd_mul_right (New.towerDeg D.towerExp)) τ = 1}

def shiftedWeight (i : ℕ) (σ : D.Φ) : ℕ := D.weight σ + (i + 1) * D.halfGap
def liftWeight (j : ℕ) (σ : D.Φ) : ℕ := D.shiftedWeight (2 * j) σ

/-- `s_fin(y,σ) = ∑_{1≤ν≤a} Λ_K(ν) (y/ν - κ(-νσ))₊`. -/
def primeSum (y : ℝ) (σ : D.Φ) : ℝ :=
  ∑ ν ∈ Finset.Icc 1 D.a,
    New.lambdaKResidueClass P.d 1 ν * max (y / ν - D.weight (D.placeOfInt (-ν) * σ)) 0

abbrev errorUnit : ℝ := D.f * D.a * D.logB ^ 3

/-- `s_∞(j) = log j! + j log (M/Ω)`, `Ω = bigOmega`. -/
def jetSize (j : ℕ) : ℝ := log j.factorial + j * log (D.M / P.bigOmega D.towerExp)

def directionAmount : ℝ := ∑ σ : D.Φ, (D.jetSize (D.weight σ) - D.primeSum (D.weight σ) σ)

end New.Data

/-! ## The size of `N₋`: real-variable estimates -/

namespace New

open Real

/-- The root discriminant is `≥ 1` (a nonzero integer discriminant). -/
lemma Parameters.one_le_rootDisc (P : Parameters) (s : ℕ) : 1 ≤ P.rootDisc s := by
  sorry -- `2^f covol² = |disc| ∈ ℤ∖{0}`: Gram determinant of an integral basis of the Minkowski lattice

/-- `rd_E ≤ q₁ d`: `E ⊂ ℚ(ζ_{q₁ d})`, so the discriminant divides a power of the conductor. -/
lemma Parameters.rootDisc_le_conductor (P : Parameters) (s : ℕ) :
    P.rootDisc s ≤ (P.q₁ s * P.d : ℕ) := by
  sorry -- conductor–discriminant formula: `|disc| = ∏ f(χ)` over characters of `E`, each `f(χ) ≤ q₁ d`

/-- The mean of logs of numbers in `[1, e^L]` lies in `[0, L]`. -/
lemma sum_log_div_card_mem_Icc {ι : Type*} [Fintype ι] [Nonempty ι] {κ : ι → ℝ} {L : ℝ}
    (hκ : ∀ i : ι, κ i ∈ Icc 1 (exp L)) :
    (∑ i : ι, log (κ i)) / Fintype.card ι ∈ Icc 0 L := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h : ∀ i, log (κ i) ∈ Icc 0 L := fun i =>
    ⟨log_nonneg (hκ i).1, (log_le_iff_le_exp (lt_of_lt_of_le one_pos (hκ i).1)).2 (hκ i).2⟩
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (h i).1) hc.le, ?_⟩
  rw [div_le_iff₀ hc]
  calc ∑ i, log (κ i) ≤ ∑ _i : ι, L := Finset.sum_le_sum fun i _ => (h i).2
    _ = L * Fintype.card ι := by simp [mul_comm]

/-- If `M ∈ [b²⁰, b²²]` and `R ∈ [1, b]` (`b = e^L`, `L ≥ 7`), then `log (M R/2π) ∈ [19 L, 23 L]`. -/
lemma log_mul_div_two_pi_mem_Icc {M R L : ℝ} (hL : 7 ≤ L) (hM : M ∈ Icc (exp L ^ 20) (exp L ^ 22))
    (hR : R ∈ Icc 1 (exp L)) : log (M * R / (2 * π)) ∈ Icc (19 * L) (23 * L) := by
  have h2π : 2 * π ≤ exp L := by linarith [pi_le_four, add_one_le_exp L]
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM.1
  have e20 : exp L ^ 20 = exp (20 * L) := by rw [← exp_nat_mul]; norm_num
  have e22 : exp L ^ 22 = exp (22 * L) := by rw [← exp_nat_mul]; norm_num
  have e19 : exp (19 * L) * exp L = exp (20 * L) := by rw [← exp_add]; ring_nf
  constructor
  · rw [le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    calc exp (19 * L) * (2 * π) ≤ exp (19 * L) * exp L := by gcongr
      _ = exp L ^ 20 := by rw [e19, e20]
      _ ≤ M * R := by nlinarith [hM.1, hR.1]
  · rw [log_le_iff_le_exp (by positivity)]
    have : exp (23 * L) = exp (22 * L) * exp L := by rw [← exp_add]; ring_nf
    calc M * R / (2 * π) ≤ M * R := div_le_self (by nlinarith [hR.1, hMpos]) (by linarith [two_le_pi])
      _ ≤ exp (22 * L) * exp L := by rw [← e22]; exact mul_le_mul hM.2 hR.2 (by linarith [hR.1]) (by positivity)
      _ = exp (23 * L) := this.symm

/-- `m L ≤ log N₋ ≤ 24 m L` for the hypotheses of the data (`m ≥ 2`, `L ≥ 7`, weights in `[1,b]`,
`M ∈ [b²⁰, b²²]`, `q₁ d ≤ b`). A dot-product estimate: the log-level is the linear form
`m·μ + (m-1)·ν - (15/2) L` with `μ ∈ [0, L]`, `ν ∈ [19 L, 23 L]`. -/
lemma Parameters.logLevelMin_mem_Icc (P : Parameters) {s m M : ℕ} {κ : P.Φ s → ℕ} {L : ℝ}
    (hm : 2 ≤ m) (hL : 7 ≤ L) (hκ : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Icc 1 (exp L))
    (hM : (M : ℝ) ∈ Icc (exp L ^ 20) (exp L ^ 22)) (h_cond : (P.q₁ s * P.d : ℕ) ≤ exp L) :
    P.logLevelMin s m κ M L ∈ Icc (m * L) (24 * m * L) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hrd := P.one_le_rootDisc s
  have hrd' := (P.rootDisc_le_conductor s).trans h_cond
  haveI : Nonempty (P.Φ s) := ⟨1⟩
  obtain ⟨hμ0, hμL⟩ := sum_log_div_card_mem_Icc (κ := fun τ => (κ τ : ℝ)) hκ
  obtain ⟨hν0, hνL⟩ := log_mul_div_two_pi_mem_Icc hL hM ⟨hrd, hrd'⟩
  unfold Parameters.logLevelMin
  constructor <;> nlinarith
