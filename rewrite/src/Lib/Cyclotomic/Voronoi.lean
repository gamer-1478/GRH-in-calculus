import Lib.Analytic.ZeroSymmetry

/-!
# A small nonzero integer in all Stickelberger ideals, via Voronoi's congruence

Model: everything is a finite sum of integers, or an explicit integer matrix.
* The numbers `(i + 1)! Bᵢ` are the explicit integer sequence `New.OddPart.intBernoulli`, defined
  by the recursion of the Bernoulli numbers; `N ^ (e + 2) (e + 1)! (B_{e+2}(X / N) - B_{e+2})` is the
  explicit integer polynomial `New.OddPart.stickPoly` with these coefficients.
* A power sum along `a, a + N, a + 2N, …` is a difference of two values of `stickPoly`
  (telescoping), and Taylor's formula to second order gives Voronoi's congruence modulo `u²`.
* The twisted Bernoulli sum `∑ χ(a) B_{e+1}(a / N)` vanishes for characters of the parity
  `χ(-1) = (-1)^e`: pair `a` with `-a` and use `B_n(1 - x) = (-1)^n B_n(x)`. For the other parity it
  is a nonzero multiple of `L(χ, -e)` (Hurwitz's formula and the symmetry of the zeros).
* The eigenvalues `∑ χ(t) g(t)` of the integer matrix `(g(t / s))_{s,t}` on the units mod `N` are all
  nonzero, so its determinant is a nonzero integer divisible by each eigenvalue; Hadamard-type
  bounds on its entries (from the Fourier series of `B_{e+1}`) bound it.

Exports (original names): `New.OddPart.IsStickelbergerBound`, `exists_isStickelbergerBound`,
`exists_intCast_eq_factorial_mul_bernoulli`, `exists_map_eq_bernoulli_sub_comp`,
`exists_sq_dvd_factorial_mul_sum_pow_sub`, `LFunction_neg_nat_eq_zero_iff`,
`sum_mul_bernoulli_eq_neg_mul_LFunction`, `sum_mul_bernoulli_ne_zero`, `voronoi_congruence`,
`sum_range_mul_eq_sum_sum`, `voronoi_congruence_bernoulli`, `mulVec_mulChar_eq_sum_smul`,
`det_ne_zero_of_forall_sum_mul_ne_zero`, `abs_bernoulliFun_lt`,
`exists_modEq_one_coprime_dvd_of_prime`, `mul_sub_one_mul_le_two_pow_of_le`, and
`Nat.ModEq.coprime_of_modEq_one`. New: `intBernoulli`, `intCast_intBernoulli`, `stickCoeff`,
`stickPoly`, `map_stickPoly`, `factorial_dvd_stick`, `sum_units_eq_sum`,
`int_bernoulli_neg_val`, `pow_le_two_pow_mul`.

Sources: K. Ireland, M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., 1990,
ch. 15; L. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., 1997, §4.1 and Cor. 5.15
(generalised Bernoulli numbers, Voronoi's congruence); M. Eberl, *Kummer's congruence*, Archive of
Formal Proofs 2024 (all cited from memory).
-/

open Finset DirichletCharacter Matrix Nat Polynomial Complex NeZero ZMod Real

/-- A number `≡ 1 mod b` is prime to `b`: `gcd(a, b) = gcd(1, b) = 1`. -/
lemma Nat.ModEq.coprime_of_modEq_one {a b : ℕ} (h : a ≡ 1 [MOD b]) : a.Coprime b :=
  (Nat.ModEq.gcd_eq h).trans (Nat.gcd_one_left b)

namespace New.OddPart

variable (N e : ℕ) [NeZero N]

/-! ## Integer Bernoulli numbers and an integer Bernoulli polynomial -/

/-- The integers `(i + 1)! Bᵢ`, defined by the recursion
`(n + 1)! Bₙ = -∑_{k < n} (n! / (k + 1)!) · C(n + 1, k) · (k + 1)! B_k` for `n ≥ 1`. -/
def intBernoulli : ℕ → ℤ
  | 0 => 1
  | n + 1 => -∑ k : Fin (n + 1),
      (((n + 1)! / (k.val + 1)! : ℕ) : ℤ) * ((n + 2).choose k.val : ℤ) * intBernoulli k.val
decreasing_by exact k.isLt

/-- The integer `intBernoulli i` is `(i + 1)! Bᵢ`. -/
theorem intCast_intBernoulli (i : ℕ) : (intBernoulli i : ℚ) = (i + 1)! * _root_.bernoulli i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rcases i with _ | n
  · simp [intBernoulli]
  -- the defining relation `∑_{k ≤ n + 1} C(n + 2, k) B_k = 0`, with its top term split off
  have h_top : ((n + 2 : ℕ) : ℚ) * _root_.bernoulli (n + 1) =
      -∑ k ∈ range (n + 1), ((n + 2).choose k : ℚ) * _root_.bernoulli k := by
    have h := _root_.sum_bernoulli (n + 2)
    rw [if_neg (by omega), sum_range_succ, choose_succ_self_right] at h
    linear_combination h
  -- term `k` of the recursion is `(n + 1)! C(n + 2, k) B_k`
  have h_term (k : ℕ) (hk : k < n + 1) :
      (((n + 1)! / (k + 1)! : ℕ) : ℚ) * ((n + 2).choose k : ℚ) * (intBernoulli k : ℚ) =
        (n + 1)! * (((n + 2).choose k : ℚ) * _root_.bernoulli k) := by
    have h_div : (((n + 1)! / (k + 1)! : ℕ) : ℚ) * (k + 1)! = (n + 1)! := by
      exact_mod_cast Nat.div_mul_cancel (factorial_dvd_factorial (by omega : k + 1 ≤ n + 1))
    rw [ih k (by omega)]
    linear_combination ((n + 2).choose k : ℚ) * _root_.bernoulli k * h_div
  calc (intBernoulli (n + 1) : ℚ)
      = -∑ k ∈ range (n + 1),
          (((n + 1)! / (k + 1)! : ℕ) : ℚ) * ((n + 2).choose k : ℚ) * (intBernoulli k : ℚ) := by
        rw [intBernoulli, Int.cast_neg, Int.cast_sum, ← Fin.sum_univ_eq_sum_range
          (fun k ↦ (((n + 1)! / (k + 1)! : ℕ) : ℚ) * ((n + 2).choose k : ℚ) * (intBernoulli k : ℚ))]
        simp only [Int.cast_mul, Int.cast_natCast]
    _ = -((n + 1)! * ∑ k ∈ range (n + 1), ((n + 2).choose k : ℚ) * _root_.bernoulli k) := by
        rw [mul_sum]
        exact congr_arg Neg.neg (sum_congr rfl fun k hk ↦ h_term k (mem_range.mp hk))
    _ = (n + 1 + 1)! * _root_.bernoulli (n + 1) := by
        rw [factorial_succ (n + 1)]
        push_cast at h_top ⊢
        linear_combination (-((n + 1)! : ℚ)) * h_top

/-- For every `i`, the number `(i + 1)! Bᵢ` is an integer. -/
lemma exists_intCast_eq_factorial_mul_bernoulli (i : ℕ) :
    ∃ c : ℤ, (c : ℚ) = (i + 1)! * _root_.bernoulli i :=
  ⟨intBernoulli i, intCast_intBernoulli i⟩

omit [NeZero N] in
/-- `(e + 2 - k)!` divides `(e + 1)! C(e + 2, k + 1)` for `k ≤ e + 1`: for `k = 0` the product is
`(e + 2)!`, and otherwise `e + 2 - k ≤ e + 1`. -/
lemma factorial_dvd_stick (k : ℕ) (hk : k ≤ e + 1) :
    (e + 2 - k)! ∣ (e + 1)! * (e + 2).choose (k + 1) := by
  rcases k with _ | k
  · refine ⟨1, ?_⟩
    rw [choose_one_right, Nat.sub_zero, mul_one, factorial_succ (e + 1)]
    ring
  · exact Dvd.dvd.mul_right (factorial_dvd_factorial (by omega)) _

omit [NeZero N] in
/-- The coefficient of `X ^ (k + 1)` in `stickPoly`: the integer `(e + 1)! C(e + 2, k + 1) N^j B_j`,
`j = e + 1 - k`, written as `[(e + 1)! C(e + 2, k + 1) / (j + 1)!] · intBernoulli j · N^j`. -/
def stickCoeff (k : ℕ) : ℤ :=
  (((e + 1)! * (e + 2).choose (k + 1) / (e + 2 - k)! : ℕ) : ℤ) * intBernoulli (e + 1 - k) *
    (N : ℤ) ^ (e + 1 - k)

omit [NeZero N] in
/-- The integer polynomial `(e + 1)! N ^ (e + 2) (B_{e+2}(X / N) - B_{e+2})`, coefficient by
coefficient. -/
noncomputable def stickPoly : ℤ[X] := ∑ k ∈ range (e + 2), C (stickCoeff N e k) * X ^ (k + 1)

/-- Read in `ℚ[X]`, `stickPoly` is `(e + 1)! N ^ (e + 2) (B_{e+2}(X / N) - B_{e+2})`. -/
theorem map_stickPoly : (stickPoly N e).map (Int.castRingHom ℚ) =
    C (((e + 1)! : ℚ) * N ^ (e + 2)) *
      (Polynomial.bernoulli (e + 2) - C (_root_.bernoulli (e + 2))).comp (C (N : ℚ)⁻¹ * X) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne N)
  -- `B_{e+2}(X) - B_{e+2} = ∑_{k ≤ e+1} B_{e+1-k} C(e+2, k+1) X^{k+1}`
  have h_expand : Polynomial.bernoulli (e + 2) - C (_root_.bernoulli (e + 2)) =
      ∑ k ∈ range (e + 2), C (_root_.bernoulli (e + 1 - k) * (e + 2).choose (k + 1)) *
        X ^ (k + 1) := by
    rw [Polynomial.bernoulli_def, sum_range_succ', Nat.sub_zero, choose_zero_right, Nat.cast_one,
      mul_one, monomial_zero_left, add_sub_cancel_right]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, show e + 2 - (k + 1) = e + 1 - k by omega]
  rw [h_expand, Polynomial.sum_comp, mul_sum, stickPoly, Polynomial.map_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ e + 1 := by simpa [Nat.lt_succ_iff] using mem_range.mp hk
  obtain ⟨q, hq⟩ := factorial_dvd_stick e k hk'
  have h_q : ((e + 1)! * (e + 2).choose (k + 1) / (e + 2 - k)! : ℕ) = q := by
    rw [hq, Nat.mul_div_cancel_left _ (factorial_pos _)]
  have h_q_cast : ((e + 2 - k)! : ℚ) * q = (e + 1)! * ((e + 2).choose (k + 1) : ℚ) := by
    exact_mod_cast hq.symm
  have h_pow : (N : ℚ) ^ (e + 2) * (N : ℚ)⁻¹ ^ (k + 1) = N ^ (e + 1 - k) := by
    rw [show e + 2 = (e + 1 - k) + (k + 1) by omega, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hN, one_pow, mul_one]
  have h_fact : ((e + 1 - k + 1)! : ℚ) = (e + 2 - k)! := by
    rw [show e + 1 - k + 1 = e + 2 - k by omega]
  -- both sides are `C (coefficient) * X ^ (k + 1)`
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, mul_comp, C_comp,
    X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  simp only [stickCoeff, h_q, eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
    intCast_intBernoulli, h_fact]
  linear_combination (_root_.bernoulli (e + 1 - k) * (N : ℚ) ^ (e + 1 - k)) * h_q_cast -
    ((e + 1)! * ((e + 2).choose (k + 1) : ℚ) * _root_.bernoulli (e + 1 - k)) * h_pow

/-- The polynomial `(e + 1)! N ^ (e + 2) (B_{e+2}(X / N) - B_{e+2}(0))` has integer coefficients. -/
lemma exists_map_eq_bernoulli_sub_comp :
    ∃ p : ℤ[X], p.map (Int.castRingHom ℚ) = C (((e + 1)! : ℚ) * N ^ (e + 2)) *
      (Polynomial.bernoulli (e + 2) - C (_root_.bernoulli (e + 2))).comp (C (N : ℚ)⁻¹ * X) :=
  ⟨stickPoly N e, map_stickPoly N e⟩

/-! ## Power sums along an arithmetic progression -/

/-- Power sums along an arithmetic progression. For a natural number `a`, the number
`β = (e + 2)! N ^ (e + 1) B_{e+1}(a / N)` is an integer, and for every `u`,
`(e + 2)! ∑_{i<u} (a + i N) ^ (e + 1) ≡ β u` modulo `u²`. -/
theorem exists_sq_dvd_factorial_mul_sum_pow_sub (a : ℕ) :
    ∃ β : ℤ,
      (β : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N) ∧
      ∀ u : ℕ, (u : ℤ) ^ 2 ∣ (e + 2)! * ∑ i ∈ range u, ((a : ℤ) + i * N) ^ (e + 1) - β * u := by
  -- `p = stickPoly` has `p(t + N) - p(t) = N (e + 2)! t^(e+1)`; sum this along the progression and
  -- expand `p(a + u N)` to second order around `a`. Then `β = p'(a)`.
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne N)
  set p := stickPoly N e with hp_def
  have h_val (t : ℤ) : ((p.eval t : ℤ) : ℚ) = (e + 1)! * N ^ (e + 2) *
      ((Polynomial.bernoulli (e + 2)).eval ((t : ℚ) / N) - _root_.bernoulli (e + 2)) := by
    have h := Polynomial.eval_intCast_map (Int.castRingHom ℚ) p t
    rw [map_stickPoly, Int.cast_id] at h
    rw [← eq_intCast (Int.castRingHom ℚ), ← h]
    simp [eval_comp, div_eq_inv_mul]
  -- one step along the progression
  have h_step (t : ℤ) : p.eval (t + N) - p.eval t = N * ((e + 2)! * t ^ (e + 1)) := by
    apply Int.cast_injective (α := ℚ)
    have h_arg : ((t + N : ℤ) : ℚ) / N = 1 + (t : ℚ) / N := by
      push_cast
      field_simp
      ring
    rw [Int.cast_sub, h_val, h_val, h_arg, bernoulli_eval_one_add]
    push_cast
    rw [factorial_succ (e + 1), div_pow]
    push_cast
    field_simp
    ring
  -- `u` steps: a telescoping sum
  have h_tele (u : ℕ) : p.eval (a + u * N : ℤ) - p.eval (a : ℤ) =
      N * ((e + 2)! * ∑ i ∈ range u, ((a : ℤ) + i * N) ^ (e + 1)) := by
    have h := Finset.sum_range_sub (fun i : ℕ ↦ p.eval ((a : ℤ) + i * N)) u
    simp only [Nat.cast_zero, zero_mul, add_zero] at h
    rw [← h, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_succ, _root_.add_one_mul, ← add_assoc, h_step]
  refine ⟨p.derivative.eval (a : ℤ), ?_, fun u ↦ ?_⟩
  · -- `p'(a) = (e + 1)! N ^ (e + 2) · N⁻¹ · (e + 2) B_{e+1}(a / N)`
    have h_der := Polynomial.eval_intCast_map (Int.castRingHom ℚ) p.derivative a
    rw [← derivative_map, map_stickPoly, Int.cast_id] at h_der
    rw [← eq_intCast (Int.castRingHom ℚ), ← h_der]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, derivative_sub,
      derivative_bernoulli_add_one, sub_zero, derivative_X, mul_one, eval_mul, eval_C, eval_comp,
      eval_X, eval_natCast, eval_add, eval_one, Int.cast_natCast]
    rw [factorial_succ (e + 1)]
    push_cast
    field_simp
    ring
  · -- Taylor: `p(a + u N) = p(a) + p'(a) u N + k (u N)²`; divide by `N`
    obtain ⟨k, hk⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add (a : ℤ) (u * N)
    refine ⟨k * N, mul_left_cancel₀ (Nat.cast_ne_zero.mpr (ne N) : (N : ℤ) ≠ 0) ?_⟩
    linear_combination -(h_tele u) - hk

/-! ## The Stickelberger property -/

/-- The Stickelberger property of `X` for `N` and `e`: a divisibility for each prime, and a
congruence for the Stickelberger sums. -/
structure IsStickelbergerBound (X : ℕ) : Prop where
  /-- For every prime `l`, some `c ≡ 1 mod N` prime to `l` has
  `(c ^ e - 1) (c ^ (e + 1) - 1) ∣ X`. -/
  exists_modEq_one_coprime_dvd {l : ℕ} (hl : l.Prime) :
    ∃ c : ℕ, c ≡ 1 [MOD N] ∧ l.Coprime c ∧ (c ^ e - 1) * (c ^ (e + 1) - 1) ∣ X
  /-- Let `c ≡ 1 mod N`, and let `ψ` be a character mod `N` with values in a domain `O` of
  characteristic `0` and `ψ(-1) = -(-1) ^ e`. Then some `w` in `O`, the same for every `m`, has
  `(c ^ (e + 1) - 1) X ≡ 2 w ∑ ⌊c a / (N m)⌋ a ^ e ψ(a)` modulo `m` for all `m ≥ 1` prime to `c`,
  the sum over `0 ≤ a < N m`. -/
  exists_natCast_dvd_sub_mul_sum {c : ℕ} (hc : c ≡ 1 [MOD N]) (O : Type) [CommRing O] [IsDomain O]
    [CharZero O] (ψ : DirichletCharacter O N) (hψ : ψ (-1) = -(-1) ^ e) :
    ∃ w : O, ∀ (m : ℕ) [NeZero m], m.Coprime c →
      (m : O) ∣
        (c ^ (e + 1) - 1) * X - 2 * w * ∑ a ∈ range (N * m), ↑(c * a / (N * m)) * (a ^ e * ψ a)

/-! ## Twisted Bernoulli sums: Hurwitz's formula, parity and non-vanishing -/

/-- Hurwitz's formula for the twisted Bernoulli sums. Let `χ` be a complex Dirichlet character
mod `N`, let `e ≥ 1`, and let `β a` be the integer `(e + 2)! N ^ (e + 1) B_{e+1}(a / N)`. Then
`∑ χ(a) β a = -(e + 2)! (e + 1) N L(χ, -e)`, the sum over `0 ≤ a < N`. -/
theorem sum_mul_bernoulli_eq_neg_mul_LFunction (χ : DirichletCharacter ℂ N) (he : e ≠ 0)
    (β : ℕ → ℤ) (hβ : ∀ a : ℕ,
      (β a : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N)) :
    ∑ a : ZMod N, χ a * β a.val = -((e + 2)! * (e + 1) * N * χ.LFunction (-e)) := by
  -- By definition `L(χ, s) = N^{-s} ∑_a χ(a) ζ(a / N, s)`, and at `s = -e`, for `0 ≤ x ≤ 1`,
  -- `ζ(x, -e) = -B_{e+1}(x) / (e + 1)`.
  have h_L : χ.LFunction (-e) =
      N ^ e * ∑ a : ZMod N, χ a * HurwitzZeta.hurwitzZeta (toAddCircle a) (-e) := by
    simp [DirichletCharacter.LFunction, ZMod.LFunction]
  have h_one (a : ZMod N) : (β a.val : ℂ) =
      -((e + 1) * N ^ (e + 1) * (e + 2)! * HurwitzZeta.hurwitzZeta (toAddCircle a) (-e)) := by
    have h_x : ((a.val : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by exact_mod_cast (NeZero.pos N))]
      exact_mod_cast a.val_le
    have h_ne : ((e : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
    -- `β a`, read in `ℂ`
    have h_β : (β a.val : ℂ) =
        (e + 2)! * N ^ (e + 1) * aeval ((a.val : ℂ) / N) (Polynomial.bernoulli (e + 1)) := by
      have h := congr_arg (algebraMap ℚ ℂ) (hβ a.val)
      simp only [map_intCast, map_mul, map_natCast, map_pow] at h
      rw [h, ← aeval_algebraMap_apply_eq_algebraMap_eval, map_div₀, map_natCast, map_natCast]
    rw [h_β, toAddCircle_apply, HurwitzZeta.hurwitzZeta_neg_nat he h_x, eval_map_algebraMap]
    push_cast
    field_simp
  rw [h_L, mul_sum, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [h_one]
  ring

/-- The Bernoulli integers at `-a` and at `a` differ by the sign `(-1)^(e+1)`: the reflection
`B_{e+1}(1 - x) = (-1)^(e+1) B_{e+1}(x)`, with `B_{e+1}(1) = B_{e+1}(0)` at `a = 0`. -/
lemma int_bernoulli_neg_val (he : e ≠ 0) (β : ℕ → ℤ) (hβ : ∀ a : ℕ,
      (β a : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N))
    (a : ZMod N) : β (-a).val = (-1) ^ (e + 1) * β a.val := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne N)
  -- the argument `val (-a) / N` is `1 - val a / N`, or `0 = B`-equivalent to `1` when `a = 0`
  have h_arg : (Polynomial.bernoulli (e + 1)).eval (((-a).val : ℚ) / N) =
      (Polynomial.bernoulli (e + 1)).eval (1 - (a.val : ℚ) / N) := by
    by_cases ha : a = 0
    · subst ha
      have h_one := bernoulli_eval_one_add (e + 1) 0
      simp only [add_zero, Nat.add_sub_cancel, zero_pow he, mul_zero] at h_one
      simp [h_one]
    · haveI : NeZero a := ⟨ha⟩
      rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub a.val_le]
      congr 1
      rw [sub_div, div_self hN]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hβ, hβ, h_arg, bernoulli_eval_one_sub]
  ring

/-- Trivial zeros: for a complex Dirichlet character χ mod N, not necessarily primitive, and
e ≥ 1, L(χ, −e) = 0 exactly when χ(−1) = (−1)^e. -/
lemma LFunction_neg_nat_eq_zero_iff (χ : DirichletCharacter ℂ N) (he : e ≠ 0) :
    χ.LFunction (-e) = 0 ↔ χ (-1) = (-1) ^ e := by
  constructor
  · -- At a zero `-e`, either the Gamma factor vanishes, or `L(χ⁻¹, 1 + e) = 0`, impossible on
    -- `Re s ≥ 1`. The Gamma factor `Γ_ℝ(s)` (even `χ`) or `Γ_ℝ(s + 1)` (odd `χ`) vanishes only at
    -- `s = 0, -2, -4, …` or `s = -1, -3, …`, which fixes the parity of `e`.
    intro hL
    have h_re : (-(e : ℂ)).re ≠ 0 := by simpa using he
    have h_ne_one : -(e : ℂ) ≠ 1 := by
      intro h
      have h' : ((e + 1 : ℕ) : ℂ) = 0 := by
        push_cast
        linear_combination -h
      exact Nat.succ_ne_zero e (by exact_mod_cast h')
    rcases New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero χ (-e) h_re h_ne_one hL with
      hγ | hL'
    · rcases χ.even_or_odd with hχ | hχ
      · rw [Even.gammaFactor_def hχ, Gammaℝ_eq_zero_iff] at hγ
        obtain ⟨n, hn⟩ := hγ
        have h_e : e = 2 * n := by exact_mod_cast neg_injective hn
        rw [show χ (-1) = 1 from hχ, h_e, pow_mul, neg_one_sq, one_pow]
      · rw [Odd.gammaFactor_def hχ, Gammaℝ_eq_zero_iff] at hγ
        obtain ⟨n, hn⟩ := hγ
        have h_e : e = 2 * n + 1 := by
          have h : (e : ℂ) = 2 * n + 1 := by linear_combination -hn
          exact_mod_cast h
        rw [show χ (-1) = -1 from hχ, h_e, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    · exfalso
      refine LFunction_ne_zero_of_one_le_re χ⁻¹ (.inr ?_) ?_ hL'
      · intro h
        apply he
        have h' : (e : ℂ) = 0 := by linear_combination h
        exact_mod_cast h'
      · simp
  · -- For this parity the twisted Bernoulli sum is its own negative: pair `a` with `-a`.
    intro hχ
    obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℤ, ∀ a : ℕ,
        (β a : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N) := by
      choose β hβ _ using exists_sq_dvd_factorial_mul_sum_pow_sub N e
      exact ⟨β, hβ⟩
    set S : ℂ := ∑ a : ZMod N, χ a * β a.val with hS
    have h_sq : ((-1 : ℂ) ^ e) * (-1) ^ (e + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, ← sq, ← pow_mul, mul_comm e 2, pow_mul, neg_one_sq, one_pow,
        one_mul]
    have h_neg : S = -S := by
      calc S = ∑ a : ZMod N, χ (-a) * β (-a).val :=
            (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a ↦ χ a * (β a.val : ℂ))).symm
        _ = ∑ a : ZMod N, -(χ a * β a.val) := by
            refine sum_congr rfl fun a _ ↦ ?_
            rw [int_bernoulli_neg_val N e he β hβ a, neg_eq_neg_one_mul a, map_mul, hχ]
            push_cast
            linear_combination (χ a * (β a.val : ℂ)) * h_sq
        _ = -S := by rw [sum_neg_distrib]
    have h_S : S = 0 := by linear_combination h_neg / 2
    have h_formula := sum_mul_bernoulli_eq_neg_mul_LFunction N e χ he β hβ
    rw [← hS, h_S, zero_eq_neg] at h_formula
    have h_const : ((e + 2)! : ℂ) * (e + 1) * N ≠ 0 := by
      have h1 : ((e + 2)! : ℂ) ≠ 0 := by exact_mod_cast factorial_ne_zero _
      have h2 : ((e : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
      have h3 : (N : ℂ) ≠ 0 := by exact_mod_cast ne N
      exact mul_ne_zero (mul_ne_zero h1 h2) h3
    exact (mul_eq_zero.mp h_formula).resolve_left h_const

/-- The twisted Bernoulli sums of the right parity are nonzero. Let `χ` be a complex Dirichlet
character mod `N` with `χ(-1) = -(-1) ^ e`, let `e ≥ 1`, and let `β a` be the integer
`(e + 2)! N ^ (e + 1) B_{e+1}(a / N)`. Then `∑ χ(a) β a ≠ 0`, the sum over `0 ≤ a < N`. -/
theorem sum_mul_bernoulli_ne_zero (χ : DirichletCharacter ℂ N) (he : e ≠ 0)
    (hχ : χ (-1) = -(-1) ^ e) (β : ℕ → ℤ) (hβ : ∀ a : ℕ,
      (β a : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N)) :
    ∑ a : ZMod N, χ a * β a.val ≠ 0 := by
  -- `χ(-1) = -(-1)^e ≠ (-1)^e`, so `L(χ, -e) ≠ 0`, and the sum is a nonzero multiple of it
  have h_sign : χ (-1) ≠ (-1) ^ e := by
    rw [hχ]
    intro h
    have h2 : (2 : ℂ) * (-1) ^ e = 0 := by linear_combination -h
    exact pow_ne_zero e (neg_ne_zero.mpr one_ne_zero) ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
  have h_L : χ.LFunction (-e) ≠ 0 := fun h ↦ h_sign ((LFunction_neg_nat_eq_zero_iff N e χ he).mp h)
  rw [sum_mul_bernoulli_eq_neg_mul_LFunction N e χ he β hβ, neg_ne_zero]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) h_L
  · exact_mod_cast factorial_ne_zero _
  · exact_mod_cast Nat.succ_ne_zero e
  · exact_mod_cast ne N

/-! ## Voronoi's congruence -/

omit [NeZero N] in
/-- Voronoi's congruence, twisted by a Dirichlet character χ mod N. For f = N m and c ≡ 1 mod N
prime to m, (c ^ (e + 1) - 1) ∑ χ(t) t ^ (e + 1) ≡ (e + 1) c ^ e f ∑ ⌊c t / f⌋ t ^ e χ(t) modulo f²,
both sums over 0 ≤ t < f. -/
lemma voronoi_congruence {O : Type*} [CommRing O] (χ : DirichletCharacter O N) {f m c : ℕ}
    [NeZero f] (hf : f = N * m) (hcm : m.Coprime c) (hcN : c ≡ 1 [MOD N]) :
    (f : O) ^ 2 ∣
      (c ^ (e + 1) - 1) * ∑ t : ZMod f, χ t.val * t.val ^ (e + 1) -
        (e + 1) * c ^ e * f * ∑ t : ZMod f, ↑(c * t.val / f) * (χ t.val * t.val ^ e) := by
  -- Multiplication by `c` permutes the residues mod `f`. The representative of `c t` is
  -- `c t - f k_t`, `k_t = ⌊c t / f⌋`, and `χ` takes the same value there as at `t`; expand
  -- `(c t - f k_t)^(e+1)` to first order in `f k_t`.
  have h_cf : c.Coprime f := by
    rw [hf]
    exact Nat.Coprime.mul_right hcN.coprime_of_modEq_one hcm.symm
  set u : (ZMod f)ˣ := ZMod.unitOfCoprime c h_cf with hu
  have h_cN : (c : ZMod N) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff c 1 N).mpr hcN
  have h_Nf : N ∣ f := ⟨m, hf⟩
  set S₁ : O := ∑ t : ZMod f, χ t.val * (t.val : O) ^ (e + 1) with hS₁
  set S₂ : O := ∑ t : ZMod f, (↑(c * t.val / f) : O) * (χ t.val * (t.val : O) ^ e) with hS₂
  -- the permuted copy of `S₁`
  have h_perm : S₁ = ∑ t : ZMod f, χ (u * t).val * ((u * t).val : O) ^ (e + 1) :=
    (Equiv.sum_comp (Units.mulLeft u) (fun t : ZMod f ↦ χ t.val * (t.val : O) ^ (e + 1))).symm
  have h_term (t : ZMod f) : (f : O) ^ 2 ∣
      χ (u * t).val * ((u * t).val : O) ^ (e + 1) -
        (c ^ (e + 1) * (χ t.val * (t.val : O) ^ (e + 1)) -
          (e + 1) * c ^ e * f * ((↑(c * t.val / f) : O) * (χ t.val * (t.val : O) ^ e))) := by
    set k : ℕ := c * t.val / f with hk
    -- the representative of `c t`
    have h_rep : (u * t).val = c * t.val - f * k := by
      rw [hu, ZMod.coe_unitOfCoprime, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mod_def]
    have h_le : f * k ≤ c * t.val := Nat.mul_div_le (c * t.val) f
    have h_rep_cast : ((u * t).val : O) = c * t.val + f * -k := by
      rw [h_rep, Nat.cast_sub h_le]
      push_cast
      ring
    -- `χ` is unchanged: `c t - f k ≡ c t ≡ t mod N`
    have h_char : χ ((u * t).val : ZMod N) = χ (t.val : ZMod N) := by
      congr 1
      have h_mod : ((u * t).val : ZMod N) = ((c * t.val : ℕ) : ZMod N) := by
        rw [h_rep, Nat.cast_sub h_le, Nat.cast_mul (f : ℕ) k,
          (ZMod.natCast_eq_zero_iff f N).mpr h_Nf, zero_mul, sub_zero]
      rw [h_mod, Nat.cast_mul, h_cN, one_mul]
    have h_binom := sq_dvd_add_pow_sub_sub ((f : O) * -k) ((c : O) * t.val) (e + 1)
    rw [show e + 1 - 1 = e by omega] at h_binom
    have h_sq : (f : O) ^ 2 ∣ ((f : O) * -k) ^ 2 := ⟨(k : O) ^ 2, by ring⟩
    obtain ⟨r, hr⟩ := h_sq.trans h_binom
    push_cast at hr
    refine ⟨χ t.val * r, ?_⟩
    rw [h_char, h_rep_cast]
    linear_combination χ (t.val : ZMod N) * hr
  -- add up the terms
  have h_total := dvd_sum fun t (_ : t ∈ univ) ↦ h_term t
  rw [sum_sub_distrib, ← h_perm, sum_sub_distrib, ← mul_sum, ← mul_sum] at h_total
  have h_target : (c ^ (e + 1) - 1) * S₁ - (e + 1) * c ^ e * f * S₂ =
      -(S₁ - (c ^ (e + 1) * S₁ - (e + 1) * c ^ e * f * S₂)) := by ring
  rw [← hS₁, ← hS₂] at h_total
  rw [h_target]
  exact (dvd_neg).mpr h_total

omit [NeZero N] in
/-- A sum over `0 ≤ t < N K` equals the double sum over `t = a + i N` with `0 ≤ a < N` and
`0 ≤ i < K`. -/
lemma sum_range_mul_eq_sum_sum {α : Type*} [AddCommMonoid α] (F : ℕ → α) (K : ℕ) :
    ∑ t ∈ range (N * K), F t = ∑ a ∈ range N, ∑ i ∈ range K, F (a + i * N) := by
  -- cut `[0, N (K + 1))` into `[0, N K)` and the block `N K + [0, N)`
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Nat.add_comm (N * K) a, Nat.mul_comm N K]

/-- Voronoi's congruence for the Stickelberger sums. Let `χ` be a character mod `N` with values in
a commutative ring without additive torsion, let `c ≡ 1 mod N` be prime to `m ≥ 1`, and let
`β a = (e + 2)! N ^ (e + 1) B_{e+1}(a / N)`. Then
`(e + 2)! (e + 1) N c ^ e ∑ ⌊c a / (N m)⌋ a ^ e χ(a) ≡ (c ^ (e + 1) - 1) ∑ χ(a) β a` modulo `m`,
the first sum over `0 ≤ a < N m` and the second over `0 ≤ a < N`. -/
theorem voronoi_congruence_bernoulli {O : Type*} [CommRing O] [HasUniqueDiv O]
    (χ : DirichletCharacter O N) {m c : ℕ} [NeZero m] (hcm : m.Coprime c) (hcN : c ≡ 1 [MOD N])
    (β : ℕ → ℤ) (hβ : ∀ a : ℕ,
      (β a : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((a : ℚ) / N)) :
    (m : O) ∣
      (e + 2)! * (e + 1) * N * c ^ e * ∑ a ∈ range (N * m), ↑(c * a / (N * m)) * (a ^ e * χ a) -
        (c ^ (e + 1) - 1) * ∑ a : ZMod N, χ a * β a.val := by
  -- (1) `(e + 2)! ∑_{t < N m} χ(t) t^(e+1) ≡ m ∑_{a < N} χ(a) β a` modulo `m²`, class by class;
  -- (2) Voronoi modulo `(N m)²`, times `(e + 2)!`; (3) combine and cancel one factor `m`.
  have h_range (f : ℕ) [NeZero f] (F : ℕ → O) : ∑ a ∈ range f, F a = ∑ a : ZMod f, F a.val := by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne f)
    exact (Fin.sum_univ_eq_sum_range F (f' + 1)).symm
  have h_class (a : ℕ) : (m : O) ^ 2 ∣
      χ a * ((e + 2)! * ∑ i ∈ range m, ((a : O) + i * N) ^ (e + 1) - β a * m) := by
    obtain ⟨β', hβ', h_dvd⟩ := exists_sq_dvd_factorial_mul_sum_pow_sub N e a
    have h_eq : β' = β a := Int.cast_injective (α := ℚ) (hβ'.trans (hβ a).symm)
    subst h_eq
    have h_O := map_dvd (Int.castRingHom O) (h_dvd m)
    simp only [eq_intCast] at h_O
    push_cast at h_O
    exact Dvd.dvd.mul_left h_O _
  obtain ⟨w, hw⟩ : (m : O) ^ 2 ∣ (e + 2)! * ∑ t ∈ range (N * m), χ t * (t : O) ^ (e + 1) -
      m * ∑ a ∈ range N, χ a * β a := by
    have h_split : (e + 2)! * ∑ t ∈ range (N * m), χ t * (t : O) ^ (e + 1) -
        m * ∑ a ∈ range N, χ a * β a = ∑ a ∈ range N,
          χ a * ((e + 2)! * ∑ i ∈ range m, ((a : O) + i * N) ^ (e + 1) - β a * m) := by
      rw [sum_range_mul_eq_sum_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      -- `χ(a + i N) = χ(a)`, so `χ(a)` comes out of the inner sum
      have h_per (i : ℕ) : χ ((a : ZMod N) + (i : ZMod N) * (N : ZMod N)) = χ (a : ZMod N) := by
        rw [ZMod.natCast_self, mul_zero, add_zero]
      simp only [Nat.cast_add, Nat.cast_mul, h_per]
      rw [← mul_sum]
      ring
    rw [h_split]
    exact dvd_sum fun a _ ↦ h_class a
  obtain ⟨v, hv⟩ := voronoi_congruence N e χ (f := N * m) rfl hcm hcN
  refine ⟨(c ^ (e + 1) - 1) * w - (e + 2)! * N ^ 2 * v, nsmul_right_injective (ne m) ?_⟩
  simp only [h_range, natCast_zmod_val, nsmul_eq_mul, Nat.cast_mul, mul_comm _ (χ _)] at hw hv ⊢
  linear_combination (c ^ (e + 1) - 1) * hw - (e + 2)! * hv

/-! ## The integer matrix of twisted sums -/

/-- A sum over the units of a function vanishing on the non-units is the sum over all residues. -/
lemma sum_units_eq_sum {O : Type*} [AddCommMonoid O] (F : ZMod N → O)
    (hF : ∀ x, ¬IsUnit x → F x = 0) : ∑ w : (ZMod N)ˣ, F w.val = ∑ x : ZMod N, F x := by
  classical
  rw [← sum_image (s := univ) (g := Units.val) (f := F) fun a _ b _ h ↦ Units.ext h]
  refine sum_subset (subset_univ _) fun x _ hx ↦ hF x ?_
  rintro ⟨w, rfl⟩
  exact hx (mem_image.mpr ⟨w, mem_univ _, rfl⟩)

/-- A matrix whose entry at `(s, t)` depends only on `t / s` has every character as an
eigenvector. -/
lemma mulVec_mulChar_eq_sum_smul (g : ZMod N → ℤ) (O : Type) [CommRing O] (ψ : MulChar (ZMod N) O) :
    (of fun s t : (ZMod N)ˣ ↦ g (t / s).val).map (↑) *ᵥ (fun t : (ZMod N)ˣ ↦ ψ t.val) =
      (∑ t : ZMod N, ψ t * g t) • fun t : (ZMod N)ˣ ↦ ψ t.val := by
  -- Row `s`: substitute `t = s w`, so the entry is `g(w)` and `ψ(s w) = ψ(s) ψ(w)`.
  funext s
  simp only [mulVec, dotProduct, map_apply, of_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.mulLeft s)]
  simp only [Equiv.coe_mulLeft, mul_div_cancel_left, Units.val_mul, map_mul]
  rw [← sum_units_eq_sum N (fun x ↦ ψ x * (g x : O)) fun x hx ↦ by simp [ψ.map_nonunit hx], sum_mul]
  refine sum_congr rfl fun w _ ↦ ?_
  ring

/-- Such a matrix has nonzero determinant if no complex eigenvalue `∑ χ t * g t` is zero. -/
lemma det_ne_zero_of_forall_sum_mul_ne_zero (g : ZMod N → ℤ)
    (hg : ∀ χ : DirichletCharacter ℂ N, ∑ t : ZMod N, χ t * g t ≠ 0) :
    (of fun s t : (ZMod N)ˣ ↦ g (t / s).val).det ≠ 0 := by
  -- A vector `w` with `w T = 0` has `w · χ = 0` for each character, since `T χ = λ_χ χ` with
  -- `λ_χ ≠ 0`. Orthogonality `∑_χ χ(a⁻¹) χ(t) = φ(N) [t = a]` then gives `φ(N) w(a) = 0`.
  set T : Matrix (ZMod N)ˣ (ZMod N)ˣ ℤ := of fun s t ↦ g (t / s).val with hT
  intro h_det
  have h_det_ℂ : (T.map ((↑) : ℤ → ℂ)).det = 0 := by
    rw [← Int.cast_det, h_det, Int.cast_zero]
  obtain ⟨w, hw_ne, hw⟩ := exists_vecMul_eq_zero_iff.mpr h_det_ℂ
  have h_orth (χ : DirichletCharacter ℂ N) :
      ∑ t : (ZMod N)ˣ, w t * χ t.val = 0 := by
    have h := congr_arg (dotProduct w) (mulVec_mulChar_eq_sum_smul N g ℂ χ)
    rw [dotProduct_mulVec, hw, zero_dotProduct, dotProduct_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hg χ)
  apply hw_ne
  funext a
  have h_sum : ∑ χ : DirichletCharacter ℂ N, χ (a⁻¹ : (ZMod N)ˣ).val *
      ∑ t : (ZMod N)ˣ, w t * χ t.val = 0 := by
    simp [h_orth]
  have h_phi : (N.totient : ℂ) * w a = 0 := by
    rw [← h_sum]
    simp only [mul_sum]
    rw [sum_comm]
    have h_row (t : (ZMod N)ˣ) : ∑ χ : DirichletCharacter ℂ N, χ (a⁻¹ : (ZMod N)ˣ).val *
        (w t * χ t.val) = w t * (if (a : ZMod N) = t then (N.totient : ℂ) else 0) := by
      have h_orthogonality := sum_char_inv_mul_char_eq ℂ a.isUnit (t : ZMod N)
      rw [← ZMod.inv_coe_unit, ← h_orthogonality, mul_sum]
      exact sum_congr rfl fun χ _ ↦ by ring
    simp only [h_row, mul_ite, mul_zero, Units.val_inj]
    rw [sum_ite_eq univ a, if_pos (mem_univ a)]
    ring
  have h_phi_ne : (N.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  simpa using (mul_eq_zero.mp h_phi).resolve_left h_phi_ne

/-! ## Size bounds -/

/-- For `e ≥ 1` and `0 ≤ x ≤ 1`, the Bernoulli function satisfies `|B_{e+1}(x)| < 17 (e + 1)!`,
by its Fourier series. -/
lemma abs_bernoulliFun_lt (he_ne : e ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |bernoulliFun (e + 1) x| < (e + 1)! * 17 := by
  -- `-(2πi)^k / k! · B_k(x) = ∑_{n ≥ 1} n^{-k} (e(n x) + (-1)^k e(-n x))`, `k = e + 1 ≥ 2`, and the
  -- `n`-th term has norm at most `2 / n²`, so `(2π)^k |B_k(x)| / k! ≤ 2 ζ(2) = π² / 3`.
  set k := e + 1 with hk_def
  have hk : 2 ≤ k := by omega
  have h_series := hasSum_one_div_nat_pow_mul_fourier hk hx
  have h_unit (n : ℤ) : ‖fourier n (x : UnitAddCircle)‖ = 1 := by
    rw [fourier_coe_apply, Complex.norm_exp]
    simp
  have h_term (n : ℕ) : ‖(1 : ℂ) / (n : ℂ) ^ k *
      (fourier n (x : UnitAddCircle) + (-1 : ℂ) ^ k * fourier (-n) (x : UnitAddCircle))‖ ≤
        2 * (1 / (n : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [zero_pow (by omega : k ≠ 0)]
    have h_pair : ‖fourier n (x : UnitAddCircle) +
        (-1 : ℂ) ^ k * fourier (-n) (x : UnitAddCircle)‖ ≤ 2 := by
      calc _ ≤ ‖fourier n (x : UnitAddCircle)‖ +
            ‖(-1 : ℂ) ^ k * fourier (-n) (x : UnitAddCircle)‖ := norm_add_le _ _
        _ = 2 := by
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, h_unit, h_unit]
            norm_num
    have h_pow : (1 : ℝ) / (n : ℝ) ^ k ≤ 1 / (n : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h1 hk)
    rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    calc 1 / (n : ℝ) ^ k * _ ≤ 1 / (n : ℝ) ^ 2 * 2 :=
          mul_le_mul h_pow h_pair (norm_nonneg _) (by positivity)
      _ = 2 * (1 / (n : ℝ) ^ 2) := by ring
  have h_bound := h_series.norm_le_of_bounded (hasSum_zeta_two.mul_left 2) h_term
  have h_norm : ‖-(2 * π * I) ^ k / (k ! : ℂ) * (bernoulliFun k x : ℂ)‖ =
      (2 * π) ^ k / k ! * |bernoulliFun k x| := by
    rw [norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs]
    congr 3
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos pi_pos, Complex.norm_ofNat]
  rw [h_norm] at h_bound
  have h_fact : (0 : ℝ) < k ! := by exact_mod_cast factorial_pos k
  have h_base : (1 : ℝ) ≤ (2 * π) ^ k := one_le_pow₀ (by linarith [two_le_pi])
  have h_mul : (2 * π) ^ k * |bernoulliFun k x| ≤ k ! * (π ^ 2 / 3) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h_fact] at h_bound
    linarith
  have h_abs : |bernoulliFun k x| ≤ k ! * (π ^ 2 / 3) :=
    le_trans (le_mul_of_one_le_left (abs_nonneg _) h_base) h_mul
  calc |bernoulliFun k x| ≤ k ! * (π ^ 2 / 3) := h_abs
    _ < k ! * 17 := by
        gcongr
        nlinarith [pi_le_four, pi_pos]

omit [NeZero N] in
/-- For a prime `l`, one of `c = 1 + N` and `c = 1 + 2 N` is prime to `l`. This `c` is `≡ 1 mod N`,
and `(c ^ e - 1) (c ^ (e + 1) - 1)` divides, for every `Y`,
`((1 + N) ^ e - 1) ((1 + N) ^ (e + 1) - 1) ((1 + 2 N) ^ e - 1) ((1 + 2 N) ^ (e + 1) - 1) Y`. -/
lemma exists_modEq_one_coprime_dvd_of_prime {l : ℕ} (hl : l.Prime) (Y : ℕ) :
    ∃ c : ℕ, c ≡ 1 [MOD N] ∧ l.Coprime c ∧ (c ^ e - 1) * (c ^ (e + 1) - 1) ∣
      ((1 + N) ^ e - 1) * ((1 + N) ^ (e + 1) - 1) *
        (((1 + N + N) ^ e - 1) * ((1 + N + N) ^ (e + 1) - 1) * Y) := by
  by_cases h₁ : l.Coprime (1 + N)
  · exact ⟨1 + N, Nat.add_mod_right 1 N, h₁, dvd_mul_of_dvd_left (dvd_refl _) _⟩
  -- otherwise `l ∣ 1 + N`; if also `l ∣ 1 + 2 N`, then `l ∣ N` and `l ∣ 1`
  have h_dvd : l ∣ 1 + N := by
    by_contra h
    exact h₁ ((Nat.Prime.coprime_iff_not_dvd hl).mpr h)
  have h₂ : l.Coprime (1 + N + N) := by
    refine (Nat.Prime.coprime_iff_not_dvd hl).mpr fun h ↦ hl.ne_one ?_
    have h_N : l ∣ N := by
      simpa using Nat.dvd_sub h h_dvd
    have h_one : l ∣ 1 := by
      simpa using Nat.dvd_sub h_dvd h_N
    exact Nat.dvd_one.mp h_one
  refine ⟨1 + N + N, ?_, h₂, Dvd.dvd.mul_left (dvd_mul_of_dvd_left (dvd_refl _) _) _⟩
  simp [Nat.ModEq, Nat.add_mod_right]

omit [NeZero N] in
/-- `a ^ b ≤ 2 ^ (y b)` for `a ≤ y`, from `a < 2 ^ a`. -/
lemma pow_le_two_pow_mul {a y : ℕ} (ha : a ≤ y) (b : ℕ) : a ^ b ≤ 2 ^ (y * b) :=
  calc a ^ b ≤ (2 ^ y) ^ b :=
        Nat.pow_le_pow_left ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos ha)) b
    _ = 2 ^ (y * b) := (pow_mul 2 y b).symm

omit [NeZero N] in
/-- The size bound for `X`. If `d ≤ (φ N)! (64 M) ^ φ N`, where
`M = (e + 2)! Nᵉ⁺¹ (e + 1)!`, then
`((1 + N)ᵉ - 1) ((1 + N)ᵉ⁺¹ - 1) ((1 + 2 N)ᵉ - 1) ((1 + 2 N)ᵉ⁺¹ - 1) d ≤ 2 ^ (N + e + 3) ^ 6`. -/
lemma mul_sub_one_mul_le_two_pow_of_le {d : ℕ}
    (hd : d ≤ (φ N)! * ((e + 2)! * N ^ (e + 1) * (e + 1)! * 2 ^ 6) ^ φ N) :
    ((1 + N) ^ e - 1) * ((1 + N) ^ (e + 1) - 1) *
      (((1 + N + N) ^ e - 1) * ((1 + N + N) ^ (e + 1) - 1) * d) ≤ 2 ^ (N + e + 3) ^ 6 := by
  -- With `y = N + e + 3`: every base is `≤ 2 y` and every exponent `≤ y`, so each of the four
  -- factors is `≤ 2^(2y²)`; `(φ N)! ≤ y^y ≤ 2^(y²)`; `64 M ≤ 2^(3y² + 6)`. The exponents add up to
  -- `3y³ + 9y² + 6y ≤ y⁶`, as `y ≥ 4`.
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp
  set y := N + e + 3 with hy
  have hy4 : 4 ≤ y := by omega
  have h_factor {b c : ℕ} (hb : b ≤ 2 * y) (hc : c ≤ y) : b ^ c - 1 ≤ 2 ^ (2 * y * y) :=
    (Nat.sub_le _ _).trans ((pow_le_two_pow_mul hb c).trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hc)))
  have h_phi : φ N ≤ y := (Nat.totient_le N).trans (by omega)
  have h_self {a : ℕ} (ha : a ≤ y) : a ^ a ≤ 2 ^ (y * y) :=
    (pow_le_two_pow_mul ha a).trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ ha))
  have h_fact {a : ℕ} (ha : a ≤ y) : a ! ≤ 2 ^ (y * y) := (Nat.factorial_le_pow a).trans (h_self ha)
  have h_M : (e + 2)! * N ^ (e + 1) * (e + 1)! * 2 ^ 6 ≤ 2 ^ (3 * (y * y) + 6) := by
    have h_N : N ^ (e + 1) ≤ 2 ^ (y * y) :=
      (pow_le_two_pow_mul (by omega : N ≤ y) (e + 1)).trans
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega)))
    calc (e + 2)! * N ^ (e + 1) * (e + 1)! * 2 ^ 6
        ≤ 2 ^ (y * y) * 2 ^ (y * y) * 2 ^ (y * y) * 2 ^ 6 := by
          gcongr
          · exact h_fact (by omega)
          · exact h_fact (by omega)
      _ = 2 ^ (3 * (y * y) + 6) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1
          ring
  have h_d : d ≤ 2 ^ (y * y + (3 * (y * y) + 6) * y) :=
    calc d ≤ (φ N)! * ((e + 2)! * N ^ (e + 1) * (e + 1)! * 2 ^ 6) ^ φ N := hd
      _ ≤ 2 ^ (y * y) * (2 ^ (3 * (y * y) + 6)) ^ y :=
          Nat.mul_le_mul (h_fact h_phi)
            ((Nat.pow_le_pow_left h_M _).trans (Nat.pow_le_pow_right (pow_pos two_pos _) h_phi))
      _ = 2 ^ (y * y + (3 * (y * y) + 6) * y) := by rw [← pow_mul, ← pow_add]
  have h_exp : 4 * (2 * y * y) + (y * y + (3 * (y * y) + 6) * y) ≤ y ^ 6 := by
    have h3 : 64 ≤ y ^ 3 := by
      calc 64 = 4 ^ 3 := by norm_num
        _ ≤ y ^ 3 := Nat.pow_le_pow_left hy4 3
    have h6 : 64 * y ^ 3 ≤ y ^ 6 := by
      calc 64 * y ^ 3 ≤ y ^ 3 * y ^ 3 := Nat.mul_le_mul_right _ h3
        _ = y ^ 6 := by ring
    have h_yy : y * y ≤ y ^ 3 := by
      calc y * y = y * y * 1 := by ring
        _ ≤ y * y * y := Nat.mul_le_mul_left _ (by omega)
        _ = y ^ 3 := by ring
    have h_y : y ≤ y ^ 3 := (Nat.le_mul_self y).trans h_yy
    nlinarith [h_yy, h_y, h6]
  calc ((1 + N) ^ e - 1) * ((1 + N) ^ (e + 1) - 1) *
        (((1 + N + N) ^ e - 1) * ((1 + N + N) ^ (e + 1) - 1) * d)
      ≤ 2 ^ (2 * y * y) * 2 ^ (2 * y * y) *
          (2 ^ (2 * y * y) * 2 ^ (2 * y * y) * 2 ^ (y * y + (3 * (y * y) + 6) * y)) := by
        gcongr
        · exact h_factor (by omega) (by omega)
        · exact h_factor (by omega) (by omega)
        · exact h_factor (by omega) (by omega)
        · exact h_factor (by omega) (by omega)
    _ = 2 ^ (4 * (2 * y * y) + (y * y + (3 * (y * y) + 6) * y)) := by
        simp only [← pow_add]
        congr 1
        ring
    _ ≤ 2 ^ y ^ 6 := Nat.pow_le_pow_right two_pos h_exp

/-! ## The main result -/

/-- For `N, e ≥ 1` there is an integer `1 ≤ X ≤ 2^{(N+e+3)^6}` with the Stickelberger property
`New.OddPart.IsStickelbergerBound N e X`, namely a divisibility condition for each prime together
with a congruence for the Stickelberger sums. It comes from one integer matrix over the units mod
`N` whose eigenvalues are built from the twisted Bernoulli sums; Voronoi's congruence links these
sums to the Stickelberger sums.

This is a finite-level analogue of the interpolation property of Kubota–Leopoldt ℓ-adic L-functions
at negative integers; no ℓ-adic L-function appears, and the interpolation formula itself is not
asserted. -/
lemma exists_isStickelbergerBound (he : e ≠ 0) :
    ∃ X ≠ (0 : ℕ), X ≤ 2 ^ (N + e + 3) ^ 6 ∧ IsStickelbergerBound N e X := by
  -- The integers `b t = (e + 2)! N^(e+1) B_{e+1}(t / N)` and the weights
  -- `g t = 2 b t + (-1)^e [t = 1] + [t = -1]`; the matrix `T = (g(t / s))` on the units mod `N` has
  -- eigenvalue `2 ∑ χ b + (-1)^e + χ(-1)` at the character `χ`. This is `2 ∑ χ b` for the parity
  -- `χ(-1) = -(-1)^e`, and `2 (-1)^e` for the other one, where `∑ χ b = 0`.
  have hN : N ≠ 0 := ne N
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℤ, ∀ t : ℕ,
      (b t : ℚ) = (e + 2)! * N ^ (e + 1) * (Polynomial.bernoulli (e + 1)).eval ((t : ℚ) / N) := by
    choose b hb _ using exists_sq_dvd_factorial_mul_sum_pow_sub N e
    exact ⟨b, hb⟩
  set M : ℕ := (e + 2)! * N ^ (e + 1) * (e + 1)! with hM
  let g (t : ZMod N) : ℤ :=
    2 * b t.val + (if t = 1 then (-1) ^ e else 0) + if t = -1 then 1 else 0
  let T : Matrix (ZMod N)ˣ (ZMod N)ˣ ℤ := of fun s t ↦ g (t / s).val
  -- the eigenvalue, in any commutative ring
  have h_value (O : Type) [CommRing O] (χ : DirichletCharacter O N) :
      ∑ t, χ t * (g t : O) = 2 * ∑ t : ZMod N, χ t * b t.val + ((-1) ^ e + χ (-1)) := by
    simp only [g, Int.cast_add, Int.cast_mul, Int.cast_ofNat, apply_ite (Int.cast (R := O)),
      Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_zero, mul_add, sum_add_distrib, mul_ite,
      mul_zero, sum_ite_eq', mem_univ, if_true, map_one, mul_one, mul_sum]
    ring_nf
  -- no complex eigenvalue vanishes
  have h_eigen_ne (χ : DirichletCharacter ℂ N) : ∑ t, χ t * (g t : ℂ) ≠ 0 := by
    rw [h_value]
    have h_pm : χ (-1) = -(-1) ^ e ∨ χ (-1) = (-1) ^ e := by
      rcases χ.even_or_odd with hχ | hχ <;> rcases neg_one_pow_eq_or ℂ e with h | h <;>
        simp_all [DirichletCharacter.Even, DirichletCharacter.Odd]
    rcases h_pm with hχ | hχ
    · rw [hχ, add_neg_cancel, add_zero]
      exact mul_ne_zero two_ne_zero (sum_mul_bernoulli_ne_zero N e χ he hχ b hb)
    · have h_L : χ.LFunction (-e) = 0 := (LFunction_neg_nat_eq_zero_iff N e χ he).mpr hχ
      rw [sum_mul_bernoulli_eq_neg_mul_LFunction N e χ he b hb, h_L, hχ]
      simp only [mul_zero, neg_zero, zero_add]
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (pow_ne_zero e (neg_ne_zero.mpr one_ne_zero))
  have h_det_ne : T.det ≠ 0 := det_ne_zero_of_forall_sum_mul_ne_zero N g h_eigen_ne
  set X : ℕ := ((1 + N) ^ e - 1) * ((1 + N) ^ (e + 1) - 1) *
    (((1 + N + N) ^ e - 1) * ((1 + N + N) ^ (e + 1) - 1) * T.det.natAbs) with hX
  refine ⟨X, ?_, ?_, ⟨fun {l} hl ↦ ?_, fun {c} hc O _ _ _ ψ hψ ↦ ?_⟩⟩
  · -- every factor is positive
    have h_pos {a k : ℕ} (ha : 2 ≤ a) (hk : k ≠ 0) : a ^ k - 1 ≠ 0 := by
      have : 1 < a ^ k := Nat.one_lt_pow hk (by omega)
      omega
    simp only [hX, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨h_pos (by omega) he, h_pos (by omega) (by omega)⟩,
      ⟨h_pos (by omega) he, h_pos (by omega) (by omega)⟩, Int.natAbs_ne_zero.mpr h_det_ne⟩
  · -- `|b t| < 17 M`, so every entry of `T` is at most `34 M + 2 ≤ 64 M`, and Hadamard's trivial
    -- bound `|det T| ≤ (φ N)! (64 M)^φ(N)` applies
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have h_K_pos : (0 : ℝ) < (e + 2)! * N ^ (e + 1) :=
      mul_pos (by exact_mod_cast factorial_pos _) (pow_pos hN_pos _)
    have h_b (t : ℕ) (ht : t ≤ N) : |(b t : ℝ)| < M * 17 := by
      have h_x : (t : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast ht) (by positivity)⟩
      have h_real : (b t : ℝ) = (e + 2)! * N ^ (e + 1) * bernoulliFun (e + 1) ((t : ℝ) / N) := by
        have h := congr_arg (algebraMap ℚ ℝ) (hb t)
        simp only [map_intCast, map_mul, map_natCast, map_pow] at h
        rw [h, bernoulliFun, ← aeval_algebraMap_apply_eq_algebraMap_eval, eval_map_algebraMap,
          map_div₀, map_natCast, map_natCast]
      rw [h_real, abs_mul, abs_of_pos h_K_pos]
      calc ((e + 2)! * N ^ (e + 1) : ℝ) * |bernoulliFun (e + 1) ((t : ℝ) / N)|
          < ((e + 2)! * N ^ (e + 1) : ℝ) * ((e + 1)! * 17) :=
            mul_lt_mul_of_pos_left (abs_bernoulliFun_lt e he h_x) h_K_pos
        _ = M * 17 := by rw [hM]; push_cast; ring
    have h_M_pos : (1 : ℤ) ≤ M := by
      have : M ≠ 0 := by simp [hM, hN, factorial_ne_zero]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    have h_entry (s t : (ZMod N)ˣ) : |T s t| ≤ M * 2 ^ 6 := by
      set r : ZMod N := ((t / s : (ZMod N)ˣ) : ZMod N) with hr
      have h_bt : |b r.val| < M * 17 := by
        have h := h_b r.val (ZMod.val_le r)
        exact_mod_cast h
      have h1 : |(if r = 1 then (-1 : ℤ) ^ e else 0)| ≤ 1 := by split_ifs <;> simp
      have h2 : |(if r = -1 then (1 : ℤ) else 0)| ≤ 1 := by split_ifs <;> simp
      have h_T : T s t =
          2 * b r.val + (if r = 1 then (-1) ^ e else 0) + (if r = -1 then 1 else 0) := rfl
      rw [h_T]
      calc |2 * b r.val + (if r = 1 then (-1) ^ e else 0) + (if r = -1 then 1 else 0)|
          ≤ |2 * b r.val + (if r = 1 then (-1 : ℤ) ^ e else 0)| +
              |(if r = -1 then (1 : ℤ) else 0)| := abs_add_le _ _
        _ ≤ |2 * b r.val| + |(if r = 1 then (-1 : ℤ) ^ e else 0)| +
              |(if r = -1 then (1 : ℤ) else 0)| := by gcongr; exact abs_add_le _ _
        _ ≤ M * 2 ^ 6 := by
            rw [abs_mul, abs_two]
            linarith
    refine mul_sub_one_mul_le_two_pow_of_le N e ?_
    -- Hadamard's trivial bound: `|det T| ≤ (φ N)! (64 M)^φ(N)`
    have h_had : AbsoluteValue.abs T.det ≤
        (Fintype.card (ZMod N)ˣ)! • ((M * 2 ^ 6 : ℕ) : ℤ) ^ Fintype.card (ZMod N)ˣ :=
      Matrix.det_le (abv := AbsoluteValue.abs) fun s t ↦ by
        rw [AbsoluteValue.abs_apply]
        push_cast
        exact h_entry s t
    rw [AbsoluteValue.abs_apply, ZMod.card_units_eq_totient, nsmul_eq_mul,
      ← Int.natCast_natAbs, hM] at h_had
    exact_mod_cast h_had
  · exact exists_modEq_one_coprime_dvd_of_prime N e hl T.det.natAbs
  · -- the eigenvalue `λ = 2 ∑ ψ b` divides `det T` (apply the adjugate to `T ψ = λ ψ`), so `X`
    have h_eigen := mulVec_mulChar_eq_sum_smul N g O ψ
    change (T.map ((↑) : ℤ → O)) *ᵥ (fun t : (ZMod N)ˣ ↦ ψ t.val) = _ at h_eigen
    have h_adj := congr_arg (fun v ↦ (T.map ((↑) : ℤ → O)).adjugate *ᵥ v) h_eigen
    have h_dvd : ∑ t, ψ t * (g t : O) ∣ (T.det : O) := by
      refine ⟨((T.map ((↑) : ℤ → O)).adjugate *ᵥ fun t : (ZMod N)ˣ ↦ ψ t.val) 1, ?_⟩
      have h1 := congr_fun h_adj 1
      simp only [mulVec_mulVec, adjugate_mul, mulVec_smul, smul_mulVec, one_mulVec,
        Pi.smul_apply, smul_eq_mul, Units.val_one, map_one, mul_one] at h1
      rw [← Int.cast_det] at h1
      simpa using h1
    have h_parity : ∑ t, ψ t * (g t : O) = 2 * ∑ t : ZMod N, ψ t * b t.val := by
      rw [h_value, hψ, add_neg_cancel, add_zero]
    obtain ⟨u, hu⟩ : ∑ t, ψ t * (g t : O) ∣ (X : O) := by
      refine h_dvd.trans ?_
      have h_natAbs : (T.det : O) ∣ (T.det.natAbs : O) := by
        have h := map_dvd (Int.castRingHom O) (Int.dvd_natAbs.mpr (dvd_refl T.det))
        rwa [eq_intCast, eq_intCast, Int.cast_natCast] at h
      refine h_natAbs.trans ⟨((((1 + N) ^ e - 1) * ((1 + N) ^ (e + 1) - 1) *
        (((1 + N + N) ^ e - 1) * ((1 + N + N) ^ (e + 1) - 1)) : ℕ) : O), ?_⟩
      rw [hX]
      simp only [Nat.cast_mul]
      ring
    refine ⟨u * ((e + 2)! * (e + 1) * N * c ^ e), fun m _ hm ↦ ?_⟩
    obtain ⟨v, hv⟩ := voronoi_congruence_bernoulli N e ψ hm hc b hb
    refine ⟨-2 * u * v, ?_⟩
    rw [hu, h_parity]
    linear_combination -2 * u * hv

end New.OddPart
