import Lib.General.NumberTheory.EmbeddingsAndDifferent
import Lib.General.NumberTheory.FrobeniusOrbits

/-!
# ℚ(√−d) as a lattice in the plane

Model. `K = ℚ(i√d) ⊂ ℂ`; an element `u + v√−d` acts by the matrix `!![u, -d v; v, u]`; the integers
(for `d` a prime `≡ 3 mod 4`) are the lattice `ℤ + ℤβ`, `β = (1 + √−d)/2`, with norm form
`a² + ab + ((d+1)/4) b²`. A prime `p` has a degree-one place exactly when `x² − x + (d+1)/4` has a
root mod `p`, that is when `−d` is a square mod `p`; quadratic reciprocity turns this into the
Legendre symbol `(p/d)`.
-/

noncomputable section

/-! ## The field, its quadratic character and its ring of integers -/

section QuadField

open NumberField Complex Polynomial InfinitePlace Module IntermediateField AddChar Matrix

namespace New

instance (d : Nat.Primes) : Fact d.val.Prime := ⟨d.prop⟩

section Characters

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-! ### Characters and `L`-functions -/

/-- The Legendre symbol `(·/d)` as an integer-valued Dirichlet character modulo the prime `d`. -/
def chiK : DirichletCharacter ℤ d := quadraticChar (ZMod d)

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

/-- The product of `χ` modulo `N` and the Legendre symbol `(·/d)`, modulo `N * d`. -/
def quadTwist : DirichletCharacter ℂ (N * d) :=
  χ.changeLevel ⟨d, rfl⟩ * .changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ℤ ℂ))

/-- The entire function equal to `L(s, χ)`, or to `(s − 1) L(s, χ)` for principal `χ`. -/
def entireL : ℂ → ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

/-- To the right of `1` a non-principal `entireL` is the explicit series `∑ χ(n) n^(-s)`. -/
lemma entireL_eq_LSeries (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    entireL χ s = LSeries (fun n : ℕ ↦ χ n) s := by
  rw [entireL, if_neg hχ]
  exact DirichletCharacter.LFunction_eq_LSeries χ hs

/-- The real number `γ - Re L'/L(1, χ_K)`. -/
def chowlaSelbergConst : ℝ :=
  Real.eulerMascheroniConstant - (logDeriv (entireL (quadTwist (N := 1) 1 d)) 1).re
end Characters

/-- Roots of unity of coprime orders multiply to one of order `n d`, whose minimal polynomial has
degree `φ(n d)`. -/
lemma totient_mul_totient_le_finrank (d n : ℕ) [NeZero n] {M : Type} [Field M] [CharZero M]
    {x y : M} [NeZero d] [NumberField M] (h_cop : n.Coprime d) (hx : IsPrimitiveRoot x n)
    (hy : IsPrimitiveRoot y d) :
    d.totient * n.totient ≤ finrank ℚ M := by
  have h_order : orderOf (x * y) = n * d := by
    rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rwa [← hx.eq_orderOf, ← hy.eq_orderOf]), ← hx.eq_orderOf, ← hy.eq_orderOf]
  have h_prim : IsPrimitiveRoot (x * y) (n * d) := h_order ▸ IsPrimitiveRoot.orderOf (x * y)
  have h_pos : 0 < n * d := Nat.mul_pos (NeZero.pos n) (NeZero.pos d)
  have h_deg := minpoly.natDegree_le (A := ℚ) (x * y)
  rwa [← cyclotomic_eq_minpoly_rat h_prim h_pos, natDegree_cyclotomic,
    Nat.totient_mul h_cop, mul_comm] at h_deg

variable (d : ℕ)

/-! ### The field `K = ℚ(√-d)` -/

/-- The natural number d is a prime congruent to 7 modulo 8. -/
class PrimeSevenModEight extends Fact d.Prime where
  /-- `d ≡ 7` modulo `8`. -/
  mod_eight : d % 8 = 7

/-- The subfield K = ℚ(i√d) of ℂ. -/
def QuadField : IntermediateField ℚ ℂ := ℚ⟮I * √d⟯

namespace QuadField

/-- The generator √−d = i√d of K = ℚ(i√d). -/
@[simps! coe]
def sqrtNegD : QuadField d := AdjoinSimple.gen ℚ (I * √d)

lemma I_mul_sqrt_sq : (I * (√d : ℂ)) ^ 2 = -d := by
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d), ofReal_natCast, neg_one_mul]

@[local simp]
lemma sqrtNegD_sq : sqrtNegD d ^ 2 = -d := Subtype.ext (by simpa using I_mul_sqrt_sq d)

lemma isIntegral_I_mul_sqrt : IsIntegral ℚ (I * (√d : ℂ)) :=
  ⟨X ^ 2 + C (d : ℚ), monic_X_pow_add_C _ two_ne_zero, by simp [I_mul_sqrt_sq]⟩

instance : NumberField (QuadField d) where
  to_finiteDimensional := adjoin.finiteDimensional (isIntegral_I_mul_sqrt d)

instance [PrimeSevenModEight d] : Fact (d % 4 = 3) := ⟨by grind [PrimeSevenModEight]⟩

variable [h : Fact (d % 4 = 3)]

instance : NeZero d := ⟨by grind [Fact]⟩

/-- `u + v i√d = 0` forces `u = v = 0`: real and imaginary parts. -/
lemma coords_eq_zero {u v : ℚ} (huv : (u : ℂ) + v * (I * √d) = 0) : u = 0 ∧ v = 0 := by
  have hd : (√d : ℝ) ≠ 0 := by
    simp [Real.sqrt_eq_zero', NeZero.pos d, NeZero.ne d]
  have h_re := congrArg Complex.re huv
  have h_im := congrArg Complex.im huv
  simp [hd, NeZero.ne d] at h_re h_im
  exact ⟨h_re, h_im⟩

/-- For `d ≡ 3 mod 4`, the minimal polynomial of `i√d` over `ℚ` is `X ^ 2 + d`. -/
lemma minpoly_I_mul_sqrt : X ^ 2 - C (-d : ℚ) = minpoly ℚ (I * (√d : ℂ)) := by
  have h_int := isIntegral_I_mul_sqrt d
  have h_two : 2 ≤ (minpoly ℚ (I * (√d : ℂ))).natDegree := by
    rw [minpoly.two_le_natDegree_iff h_int]
    rintro ⟨q, hq⟩
    have h0 : (q : ℂ) + (-1 : ℚ) * (I * √d) = 0 := by
      rw [← hq]; simp
    exact absurd (coords_eq_zero d h0).2 (by norm_num)
  have h_monic : (X ^ 2 - C (-d : ℚ)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have h_dvd : minpoly ℚ (I * (√d : ℂ)) ∣ X ^ 2 - C (-d : ℚ) :=
    minpoly.dvd ℚ _ (by simp [I_mul_sqrt_sq])
  exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic h_int) h_monic h_dvd
    (by rw [natDegree_X_pow_sub_C]; exact h_two)

/-- For `d ≡ 3 mod 4`, the field `K = ℚ(√-d)` has degree `2` over `ℚ`. -/
lemma finrank_eq_two : finrank ℚ (QuadField d) = 2 := by
  unfold QuadField
  rw [adjoin.finrank (isIntegral_I_mul_sqrt d), ← minpoly_I_mul_sqrt, natDegree_X_pow_sub_C]

/-- The basis `(1, √−d)` of the plane. -/
def coordBasis : Basis (Fin 2) ℚ (QuadField d) :=
  basisOfLinearIndependentOfCardEqFinrank (b := ![1, sqrtNegD d])
    (LinearIndependent.pair_iff.2 fun u v huv ↦ coords_eq_zero d (by
      simpa [Algebra.smul_def] using congrArg (fun z : QuadField d ↦ (z : ℂ)) huv))
    (by rw [finrank_eq_two, Fintype.card_fin])

lemma coordBasis_zero : coordBasis d 0 = 1 := by simp [coordBasis]

lemma coordBasis_one : coordBasis d 1 = sqrtNegD d := by simp [coordBasis]

lemma exists_coords (z : QuadField d) : ∃ u v : ℚ, z = u + v * sqrtNegD d := by
  refine ⟨(coordBasis d).repr z 0, (coordBasis d).repr z 1, ?_⟩
  conv_lhs => rw [← (coordBasis d).sum_repr z]
  rw [Fin.sum_univ_two, coordBasis_zero, coordBasis_one, Algebra.smul_def, Algebra.smul_def,
    mul_one]
  simp

/-- Multiplication by `u + v√−d` as a matrix. -/
lemma leftMulMatrix_coords (u v : ℚ) :
    Algebra.leftMulMatrix (coordBasis d) (u + v * sqrtNegD d) = !![u, -(d * v); v, u] := by
  have h_sm (q : ℚ) (z : QuadField d) : q • z = (q : QuadField d) * z := by
    rw [Algebra.smul_def]; simp
  have h0 : (u + v * sqrtNegD d) * coordBasis d 0 = u • coordBasis d 0 + v • coordBasis d 1 := by
    rw [h_sm, h_sm, coordBasis_zero, coordBasis_one, mul_one, mul_one]
  have h1 : (u + v * sqrtNegD d) * coordBasis d 1 =
      (-(d * v)) • coordBasis d 0 + u • coordBasis d 1 := by
    rw [h_sm, h_sm, coordBasis_zero, coordBasis_one]
    push_cast
    linear_combination (v : QuadField d) * sqrtNegD_sq d
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hj with rfl | rfl
  · rw [h0]; fin_cases i <;> simp
  · rw [h1]; fin_cases i <;> simp

lemma trace_coords (u v : ℚ) :
    Algebra.trace ℚ (QuadField d) (u + v * sqrtNegD d) = 2 * u := by
  rw [Algebra.trace_eq_matrix_trace (coordBasis d), leftMulMatrix_coords, trace_fin_two_of, two_mul]

lemma norm_coords (u v : ℚ) :
    Algebra.norm ℚ (u + v * sqrtNegD d : QuadField d) = u ^ 2 + d * v ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (coordBasis d), leftMulMatrix_coords, det_fin_two_of]
  ring

instance : IsTotallyComplex (QuadField d) := by
  -- a real embedding would send `√−d` to a real number with negative square
  refine ⟨fun w ↦ not_isReal_iff_isComplex.mp fun hw ↦ ?_⟩
  have h_sq := congrArg (embedding_of_isReal hw) (sqrtNegD_sq d)
  rw [map_pow, map_neg, map_natCast] at h_sq
  have : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  nlinarith [sq_nonneg (embedding_of_isReal hw (sqrtNegD d))]

instance : Unique (InfinitePlace (QuadField d)) where
  default := mk (val (QuadField d)).toRingHom
  uniq w := by
    have h_card : Fintype.card (InfinitePlace (QuadField d)) = 1 := by
      have h1 := finrank_eq_two_mul_card_infinitePlace (QuadField d)
      rw [finrank_eq_two, Core.numInfPlaces] at h1
      omega
    exact Fintype.card_le_one_iff.mp h_card.le w _

/-- For y with y² = −d, the embedding of K into M sending i√d to y. -/
def embOfSqrt (d : ℕ) {M : Type} [Field M] [CharZero M] {y : M} [h : Fact (d % 4 = 3)]
    (e : y ^ 2 = -d) : QuadField d →ₐ[ℚ] M :=
  (adjoin.powerBasis (isIntegral_I_mul_sqrt d)).lift y
    (by simp [minpoly_gen, ← minpoly_I_mul_sqrt, e])

open Subalgebra Int Algebra Ideal ZMod

/-- For a prime d ≡ 3 mod 4 and a primitive d-th root of unity in M, the quadratic Gauss sum is a
square root of `−d`. -/
def embOfPrimitiveRoot (d : ℕ) {M : Type} [Field M] [CharZero M] {x : M} [h : Fact (d % 4 = 3)]
    [Fact d.Prime] (hx : IsPrimitiveRoot x d) : QuadField d →ₐ[ℚ] M :=
  embOfSqrt d (y := gaussSum ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom M))
    (zmodChar d hx.pow_eq_one)) <| by
    set χ := (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom M) with hχ
    have h_sign : quadraticChar (ZMod d) (-1) = -1 :=
      quadraticChar_neg_one_iff_not_isSquare.2 fun hs ↦
        (ZMod.exists_sq_eq_neg_one_iff.1 hs) (Fact.out : d % 4 = 3)
    have h_val : χ (-1) = -1 := by simp [hχ, h_sign]
    have h_ne : χ ≠ 1 := MulChar.ne_one_iff.2 ⟨-1, by
      rw [show (((-1 : (ZMod d)ˣ)) : ZMod d) = -1 from by simp, h_val]
      norm_num⟩
    rw [gaussSum_sq h_ne ((quadraticChar_isQuadratic _).comp _)
      (zmodChar_primitive_of_primitive_root d hx), h_val, ZMod.card, neg_one_mul]

/-- For `d ≡ 3 mod 4`, `4` divides `d + 1`. -/
@[simp]
lemma four_dvd_d_add_one : 4 ∣ d + 1 := by
  have := (Fact.out : d % 4 = 3); omega

instance : IsQuadraticExtension ℚ (QuadField d) := ⟨finrank_eq_two d⟩

instance : IsCMField (QuadField d) := .ofCMExtension ℚ _

@[simp]
lemma coe_star_eq_conj (y : QuadField d) : ((star y : QuadField d) : ℂ) = starRingEnd ℂ (y : ℂ) :=
  map_star_complex (QuadField d).val y

@[simp]
lemma star_sqrtNegD : star (sqrtNegD d) = -sqrtNegD d := Subtype.ext (by simp)

/-- `|N x| = |x|²`: both are `u² + d v²`. -/
lemma abs_norm_eq_norm_sq (x : QuadField d) : |(Algebra.norm ℚ x : ℝ)| = ‖(x : ℂ)‖ ^ 2 := by
  obtain ⟨u, v, rfl⟩ := exists_coords d x
  have h_coe : (((u : QuadField d) + v * sqrtNegD d : QuadField d) : ℂ) =
      ((u : ℝ) : ℂ) + ((v * √d : ℝ) : ℂ) * I := by
    simp; ring
  rw [norm_coords, h_coe, Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg d)]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  ring

/-- The absolute norm of `(y)` is `y ȳ`, the area ratio of the multiplication matrix. -/
lemma absNorm_span_eq_mul_star (y : 𝓞 (QuadField d)) :
    ((span {y}).absNorm : 𝓞 (QuadField d)) = y * star y := by
  have h_abs : ((span {y}).absNorm : ℝ) = |(Algebra.norm ℚ (y : QuadField d) : ℝ)| := by
    rw [absNorm_span_singleton, ← Algebra.coe_norm_int, Nat.cast_natAbs]
    push_cast
    rfl
  rw [abs_norm_eq_norm_sq] at h_abs
  refine RingOfIntegers.ext (Subtype.ext ?_)
  have h_star : ((star y : 𝓞 (QuadField d)) : QuadField d) = star (y : QuadField d) := by simp
  have h_c : (((span {y}).absNorm : ℕ) : ℂ) =
      ((y : QuadField d) : ℂ) * starRingEnd ℂ ((y : QuadField d) : ℂ) := by
    rw [Complex.mul_conj', ← ofReal_natCast, h_abs, ofReal_pow]
  simpa [h_star] using h_c

/-! ### The ring of integers of `K` -/

/-- For d ≡ 3 mod 4, the algebraic integer (1 + √−d)/2. -/
def betaK : 𝓞 (QuadField d) where
  val := (1 + sqrtNegD d) / 2
  property := by
    obtain ⟨c, hc⟩ := four_dvd_d_add_one d
    have h_d : (d : QuadField d) + 1 = 4 * c := by exact_mod_cast congrArg (Nat.cast (R := QuadField d)) hc
    refine ⟨X ^ 2 - X + C (c : ℤ), by monicity!, ?_⟩
    rw [← aeval_def]
    simp only [map_add, map_sub, map_pow, aeval_X, eq_intCast, Int.cast_natCast, map_natCast]
    linear_combination (1 / 4 : QuadField d) * sqrtNegD_sq d - (1 / 4 : QuadField d) * h_d

@[simp]
lemma coe_betaK : (betaK d : QuadField d) = (1 + sqrtNegD d) / 2 := rfl

@[simp]
lemma star_betaK : star (betaK d) = 1 - betaK d := by
  refine RingOfIntegers.ext ?_
  have h : ((star (betaK d) : 𝓞 (QuadField d)) : QuadField d) = star (betaK d : QuadField d) := by
    simp
  have h2 : star (2 : QuadField d) = 2 := by norm_num
  rw [h]
  simp only [map_sub, map_one, coe_betaK]
  rw [star_div₀, star_add, star_one, star_sqrtNegD, h2]
  ring

/-- `β (1 − β) = (d + 1)/4`, the norm of `β`. -/
lemma betaK_mul_one_sub : betaK d * (1 - betaK d) = (((d + 1) / 4 : ℕ) : 𝓞 (QuadField d)) := by
  obtain ⟨c, hc⟩ := four_dvd_d_add_one d
  have h_d : (d : QuadField d) + 1 = 4 * c := by exact_mod_cast congrArg (Nat.cast (R := QuadField d)) hc
  refine RingOfIntegers.ext ?_
  rw [hc, Nat.mul_div_cancel_left c four_pos]
  simp only [map_mul, map_sub, map_one, map_natCast, coe_betaK]
  linear_combination (-1 / 4 : QuadField d) * sqrtNegD_sq d + (1 / 4 : QuadField d) * h_d

/-- The element √−d = 2β − 1 of the ring of integers. -/
abbrev sqrtNegDInt : 𝓞 (QuadField d) := 2 * betaK d - 1

lemma coe_sqrtNegDInt : (sqrtNegDInt d : QuadField d) = sqrtNegD d := by
  simp only [map_sub, map_mul, map_one, map_ofNat, coe_betaK]; ring

/-- For `d ≡ 3 mod 4`, `(2β − 1)² = -d`. -/
lemma sqrtNegDInt_sq : sqrtNegDInt d ^ 2 = -d :=
  RingOfIntegers.ext (by simp only [map_pow, coe_sqrtNegDInt, sqrtNegD_sq, map_neg, map_natCast])

/-- For a prime `d`, every integer of `K` lies on the lattice `ℤ + ℤβ`: trace and norm are
integers, so `(2u)² + d (2v)² ∈ 4ℤ`. -/
lemma exists_int_coords [hd : Fact d.Prime] (z : 𝓞 (QuadField d)) :
    ∃ a b : ℤ, z = a + b * betaK d := by
  obtain ⟨u, v, huv⟩ := exists_coords d (z : QuadField d)
  have h_to_int {q : ℚ} (hq : IsIntegral ℤ (q : QuadField d)) : ∃ k : ℤ, (k : ℚ) = q := by
    have : IsIntegral ℤ q :=
      isIntegral_algebraMap_iff.1 (by rw [eq_ratCast (algebraMap ℚ (QuadField d)) q]; exact hq)
    simpa using IsIntegrallyClosed.isIntegral_iff.1 this
  have h_star : ((star z : 𝓞 (QuadField d)) : QuadField d) = u - v * sqrtNegD d := by
    have h : ((star z : 𝓞 (QuadField d)) : QuadField d) = star (z : QuadField d) := by simp
    have h_rat (q : ℚ) : star (q : QuadField d) = q :=
      Subtype.ext (by simp)
    rw [h, huv, star_add, star_mul', h_rat, h_rat, star_sqrtNegD]; ring
  obtain ⟨m, hm⟩ := h_to_int (q := 2 * u) (by
    have h := z.isIntegral_coe.add (star z).isIntegral_coe
    simp only [huv, h_star] at h
    convert h using 1
    · exact Subsingleton.elim _ _
    · push_cast; ring)
  obtain ⟨N, hN⟩ := h_to_int (q := u ^ 2 + d * v ^ 2) (by
    have h := z.isIntegral_coe.mul (star z).isIntegral_coe
    simp only [huv, h_star] at h
    convert h using 1
    · exact Subsingleton.elim _ _
    · push_cast
      linear_combination (v : QuadField d) ^ 2 * sqrtNegD_sq d)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℚ) = 2 * v := by
    set q : ℚ := 2 * v with hq
    have h_eq : (d : ℚ) * q ^ 2 = ((4 * N - m ^ 2 : ℤ) : ℚ) := by
      push_cast; rw [hm, hN, hq]; ring
    have h_int : (d : ℤ) * q.num ^ 2 = (4 * N - m ^ 2) * (q.den : ℤ) ^ 2 := by
      have h := h_eq
      rw [← Rat.num_div_den q, div_pow, ← mul_div_assoc, div_eq_iff (by positivity)] at h
      exact_mod_cast h
    have h_dvd : ((q.den : ℤ)) ^ 2 ∣ (d : ℤ) := by
      have h_cop : IsCoprime ((q.den : ℤ) ^ 2) (q.num ^ 2) :=
        (Int.isCoprime_iff_nat_coprime.2 (by simpa using q.reduced.symm)).pow
      exact h_cop.dvd_of_dvd_mul_right ⟨4 * N - m ^ 2, by rw [h_int, mul_comm]⟩
    have h_den : q.den = 1 := by
      have h_nat : q.den * q.den ∣ d := by
        rw [← sq]; exact_mod_cast h_dvd
      exact Nat.isUnit_iff.1 (hd.out.squarefree _ h_nat)
    exact ⟨q.num, Rat.coe_int_num_of_den_eq_one h_den⟩
  have h_eq : m ^ 2 + d * n ^ 2 = 4 * N := by
    have : ((m ^ 2 + d * n ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
      push_cast; rw [hm, hn, hN]; ring
    exact_mod_cast this
  have h_parity : (2 : ℤ) ∣ m - n := by
    have h_mod : ∀ a b : ZMod 4, a ^ 2 + 3 * b ^ 2 = 0 → 2 * (a - b) = 0 := by decide
    have h_d : ((d : ℤ) : ZMod 4) = 3 := by
      rw [Int.cast_natCast, ← ZMod.natCast_mod, (Fact.out : d % 4 = 3)]; rfl
    have h4 := congrArg (Int.cast : ℤ → ZMod 4) h_eq
    push_cast at h4
    rw [show (d : ZMod 4) = 3 by simpa using h_d, show (4 : ZMod 4) = 0 from rfl, zero_mul] at h4
    have h5 := h_mod _ _ h4
    have h6 : ((2 * (m - n) : ℤ) : ZMod 4) = 0 := by push_cast; exact h5
    have h7 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 h6
    omega
  obtain ⟨a, ha⟩ := h_parity
  have hm' : (m : QuadField d) = 2 * u := by exact_mod_cast congrArg (Rat.cast : ℚ → QuadField d) hm
  have hn' : (n : QuadField d) = 2 * v := by exact_mod_cast congrArg (Rat.cast : ℚ → QuadField d) hn
  have ha' : (m : QuadField d) - n = 2 * a := by exact_mod_cast congrArg (Int.cast (R := QuadField d)) ha
  refine ⟨a, n, RingOfIntegers.ext ?_⟩
  simp only [map_add, map_mul, map_intCast, coe_betaK, huv]
  linear_combination (-1 / 2 : QuadField d) * hm' - (sqrtNegD d / 2) * hn'
    + (1 / 2 : QuadField d) * ha'

/-- For a prime `d ≡ 7` modulo `8`, the integers of `K` are `ℤ[β]` and the different is `(√−d)`:
the dual lattice of `ℤ + ℤβ` for the trace pairing is `(√−d)⁻¹ (ℤ + ℤβ)`. -/
lemma different_eq_span_and_adjoin_betaK [PrimeSevenModEight d] :
    differentIdeal ℤ (𝓞 (QuadField d)) = span {sqrtNegDInt d} ∧ ℤ[betaK d] = ⊤ := by
  have h_top : ℤ[betaK d] = ⊤ := by
    refine top_le_iff.1 fun z _ ↦ ?_
    obtain ⟨a, b, rfl⟩ := exists_int_coords d z
    exact add_mem (intCast_mem _ a)
      (mul_mem (intCast_mem _ b) (self_mem_adjoin_singleton ℤ _))
  refine ⟨?_, h_top⟩
  set s : QuadField d := sqrtNegD d with hs
  have hs_sq : s * s = -d := by rw [← sq]; exact sqrtNegD_sq d
  have hd0 : (d : QuadField d) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hs0 : s ≠ 0 := fun h0 ↦ hd0 (by simpa [h0, eq_comm] using hs_sq)
  have h_dual_mem (x : QuadField d) :
      x ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 (QuadField d)) (QuadField d)) ↔
        ∀ w : 𝓞 (QuadField d), ∃ k : ℤ,
          (k : ℚ) = Algebra.trace ℚ (QuadField d) (x * w) := by
    rw [Submodule.mem_traceDual]
    constructor
    · intro hx w
      simpa using hx w (Submodule.mem_one.2 ⟨w, rfl⟩)
    · rintro hx _ hw
      obtain ⟨w, rfl⟩ := Submodule.mem_one.1 hw
      simpa using hx w
  have h_inv : s⁻¹ ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 (QuadField d)) (QuadField d)) := by
    refine (h_dual_mem _).2 fun w ↦ ⟨?_, ?_⟩
    · exact (exists_int_coords d w).choose_spec.choose
    · set a := (exists_int_coords d w).choose
      set b := (exists_int_coords d w).choose_spec.choose
      have hw : w = a + b * betaK d := (exists_int_coords d w).choose_spec.choose_spec
      have h_prod : s⁻¹ * (w : QuadField d) =
          ((b / 2 : ℚ) : QuadField d) + ((-(2 * a + b) / (2 * d) : ℚ) : QuadField d) * s := by
        have h_s : s⁻¹ = -s / d := by
          rw [inv_eq_of_mul_eq_one_right]
          rw [mul_div_assoc', mul_neg, hs_sq, neg_neg, div_self hd0]
        rw [hw]
        simp only [map_add, map_mul, map_intCast, coe_betaK]
        rw [← hs, h_s]
        push_cast
        field_simp
        linear_combination (-(b : QuadField d)) * hs_sq
      rw [h_prod, hs, trace_coords]
      ring
  have h_mul (x : QuadField d)
      (hx : x ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 (QuadField d)) (QuadField d))) :
      ∃ w : 𝓞 (QuadField d), (w : QuadField d) = s * x := by
    obtain ⟨u, v, rfl⟩ := exists_coords d x
    rw [h_dual_mem] at hx
    obtain ⟨m, hm⟩ := hx 1
    obtain ⟨k, hk⟩ := hx (betaK d)
    simp only [map_one, mul_one] at hm
    rw [trace_coords] at hm
    have h_beta : (u + v * sqrtNegD d) * (betaK d : QuadField d) =
        (((u - d * v) / 2 : ℚ) : QuadField d) + (((u + v) / 2 : ℚ) : QuadField d) * sqrtNegD d := by
      rw [coe_betaK]
      push_cast
      linear_combination ((v : QuadField d) / 2) * sqrtNegD_sq d
    rw [h_beta, trace_coords] at hk
    have hm' : (m : QuadField d) = 2 * u := by
      exact_mod_cast congrArg (Rat.cast : ℚ → QuadField d) hm
    have hk' : (k : QuadField d) = u - d * v := by
      have : (k : ℚ) = u - d * v := by rw [hk]; ring
      exact_mod_cast congrArg (Rat.cast : ℚ → QuadField d) this
    refine ⟨(k - m : ℤ) + (m : ℤ) * betaK d, ?_⟩
    simp only [map_add, map_mul, map_intCast, coe_betaK]
    rw [← hs]
    push_cast
    linear_combination hk' + ((s - 1) / 2) * hm' - (v : QuadField d) * hs_sq
  refine IsFractionRing.coeSubmodule_injective (𝓞 (QuadField d)) (QuadField d) ?_
  rw [coeSubmodule_differentIdeal ℤ ℚ, IsLocalization.coeSubmodule_span_singleton,
    show algebraMap (𝓞 (QuadField d)) (QuadField d) (sqrtNegDInt d) = s from coe_sqrtNegDInt d]
  refine le_antisymm (fun y hy ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨w, hw⟩ := Submodule.mem_one.1
      (Submodule.mem_div_iff_forall_mul_mem.1 hy _ h_inv)
    refine Submodule.mem_span_singleton.2 ⟨w, ?_⟩
    rw [Algebra.smul_def, hw, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine Submodule.mem_div_iff_forall_mul_mem.2 fun x hx ↦ ?_
    obtain ⟨w, hw⟩ := h_mul x hx
    refine Submodule.mem_one.2 ⟨c * w, ?_⟩
    simp only [map_mul, hw]
    rw [Algebra.smul_def, mul_assoc]

end QuadField

end New

end QuadField

/-! ## Residue degrees, Frobenius, and lifting the exponent at 2 -/

section PrimesInK

open NumberField Ideal Ideal.Quotient legendreSym CharP ZMod Int Finset

attribute [local instance] Quotient.field ZMod.algebra

namespace New

variable (F : Type*) [Field F] [NumberField F] (d p : ℕ) [hp : Fact p.Prime]

namespace FinPlace

/-! ### Primes above a rational prime -/

/-- Every rational prime lies in some finite place: `p𝓞` has index `p^n ≠ 1`, hence lies in a
maximal ideal. -/
lemma exists_natCast_mem : ∃ w : FinPlace F, (p : 𝓞 F) ∈ w.asIdeal := by
  have h_top : span {(p : 𝓞 F)} ≠ ⊤ := fun h ↦ by
    have h1 := congrArg absNorm h
    rw [absNorm_span_natCast, absNorm_top, pow_eq_one_iff,
      or_iff_left (Module.finrank_pos (R := ℤ) (M := 𝓞 F)).ne'] at h1
    exact hp.1.one_lt.ne' h1
  obtain ⟨M, hM, h_le⟩ := Ideal.exists_le_maximal _ h_top
  have h_mem : (p : 𝓞 F) ∈ M := h_le (mem_span_singleton_self _)
  refine ⟨⟨M, hM.isPrime, fun h ↦ ?_⟩, h_mem⟩
  rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at h_mem
  exact hp.1.ne_zero h_mem

variable {F p} (w : FinPlace F)

lemma charP_quotient (hw : (p : 𝓞 F) ∈ w.asIdeal) : CharP (𝓞 F ⧸ w.asIdeal) p := by
  have : Nontrivial (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  refine (CharP.charP_iff_prime_eq_zero hp.1).2 ?_
  rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]
  exact eq_zero_iff_mem.2 hw

protected lemma natCast_mem_iff_dvd (hw : (p : 𝓞 F) ∈ w.asIdeal) {n : ℕ} :
    (n : 𝓞 F) ∈ w.asIdeal ↔ p ∣ n := by
  have := w.charP_quotient hw
  rw [← CharP.cast_eq_zero_iff (𝓞 F ⧸ w.asIdeal) p,
    ← map_natCast (Ideal.Quotient.mk w.asIdeal), eq_zero_iff_mem]

/-- The residue field of a place above `p` has `p ^ f` elements, `f` the residue degree. -/
lemma q_eq_pow_inertiaDeg (hw : (p : 𝓞 F) ∈ w.asIdeal) : w.q = p ^ w.asIdeal.inertiaDeg ℤ := by
  have : w.asIdeal.LiesOver (span {(p : ℤ)}) :=
    (liesOver_span_iff w.isPrime.ne_top (Nat.prime_iff_prime_int.1 hp.1)).2 (by simpa using hw)
  exact (pow_inertiaDeg p w.asIdeal).symm

/-- `x ↦ x ^ p ^ n` is the identity on the residue field exactly when `f ∣ n` (root counting). -/
lemma inertiaDeg_dvd_iff_forall_pow_eq (hw : (p : 𝓞 F) ∈ w.asIdeal) (n : ℕ) :
    w.asIdeal.inertiaDeg ℤ ∣ n ↔
      ∀ x : 𝓞 F, Ideal.Quotient.mk w.asIdeal x ^ p ^ n = Ideal.Quotient.mk w.asIdeal x := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  have h_card : Nat.card (𝓞 F ⧸ w.asIdeal) = p ^ w.asIdeal.inertiaDeg ℤ := by
    rw [← w.q_eq_pow_inertiaDeg hw, FinPlace.q, absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 F ⧸ w.asIdeal) :=
    Nat.finite_of_card_ne_zero (h_card ▸ (pow_pos hp.1.pos _).ne')
  rw [← New.forall_pow_pow_eq_iff_dvd hp.1.one_lt h_card, Ideal.Quotient.mk_surjective.forall]

/-- Residue degree and Frobenius order together. -/
lemma exists_q_eq_pow (hw : (p : 𝓞 F) ∈ w.asIdeal) :
    ∃ f : ℕ,
      w.q = p ^ f ∧
      ∀ n : ℕ,
        f ∣ n ↔
          ∀ x : 𝓞 F, Ideal.Quotient.mk w.asIdeal x ^ p ^ n = Ideal.Quotient.mk w.asIdeal x :=
  ⟨w.asIdeal.inertiaDeg ℤ, w.q_eq_pow_inertiaDeg hw, w.inertiaDeg_dvd_iff_forall_pow_eq hw⟩

/-- A place containing `w` (as ideals) is `w`. -/
lemma eq_of_asIdeal_le {u : FinPlace F} (h : w.asIdeal ≤ u.asIdeal) : u = w :=
  IsDedekindDomain.HeightOneSpectrum.ext (w.isMaximal.eq_of_le u.isPrime.ne_top h).symm

/-- If `(a) = w`, then `w` is the only finite place that contains `a`. -/
lemma mem_asIdeal_iff_of_span_eq {a : 𝓞 F} (h_span : span {a} = w.asIdeal) (u : FinPlace F) :
    a ∈ u.asIdeal ↔ u = w := by
  refine ⟨fun h ↦ w.eq_of_asIdeal_le ?_, fun h ↦ ?_⟩
  · rw [← h_span, span_singleton_le_iff_mem]; exact h
  · rw [h, ← h_span]; exact mem_span_singleton_self a

/-- If `(a) = w w'`, then the finite places that contain `a` are `w` and `w'`. -/
lemma mem_asIdeal_iff_of_span_eq_mul {w' : FinPlace F} {a : 𝓞 F}
    (h_span : span {a} = w.asIdeal * w'.asIdeal) (u : FinPlace F) :
    a ∈ u.asIdeal ↔ u = w ∨ u = w' := by
  rw [← span_singleton_le_iff_mem, h_span, u.isPrime.mul_le]
  constructor
  · exact Or.imp w.eq_of_asIdeal_le w'.eq_of_asIdeal_le
  · exact Or.imp (fun h ↦ h ▸ le_rfl) fun h ↦ h ▸ le_rfl

end FinPlace

namespace QuadField

variable {d p} {R : Type*} [CommRing R] [CharP R p] [PrimeSevenModEight d]

/-! ### Frobenius on `√-d` -/

/-- A ring map sends `√-d` to a square root of `-d`. -/
lemma map_sqrtNegDInt_sq (φ : 𝓞 (QuadField d) →+* R) : φ (sqrtNegDInt d) ^ 2 = -d := by
  have h := congrArg φ (sqrtNegDInt_sq d)
  rwa [map_pow, map_neg, map_natCast] at h

/-- `(2 / d) = 1` since `2` is a square modulo a prime `≡ 7 mod 8`. -/
lemma chiK_two {d : ℕ} [PrimeSevenModEight d] : chiK d 2 = 1 := by
  have h_mod : d % 8 = 7 := PrimeSevenModEight.mod_eight
  have h_sq : IsSquare (2 : ZMod d) := (ZMod.exists_sq_eq_two_iff (by omega)).2 (.inr h_mod)
  have h_ne : (2 : ZMod d) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod d) ≠ 0 := fun h ↦ by
      have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 d).1 h); omega
    simpa using h
  simpa [chiK] using (quadraticChar_one_iff_isSquare h_ne).2 h_sq

/-- Reciprocity in the form needed: `(−d / p) = (p / d)` for primes `d ≡ 3 mod 4` and `p` odd. -/
lemma legendreSym_neg_eq_chiK (hp_ne_two : p ≠ 2) : legendreSym p (-(d : ℤ)) = chiK d p := by
  have hd4 : d % 4 = 3 := by
    have := PrimeSevenModEight.mod_eight (d := d); omega
  have hd2 : d ≠ 2 := by omega
  rw [chiK_eq_legendreSym, ← neg_one_mul, legendreSym.mul, legendreSym.at_neg_one hp_ne_two]
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 (hp.1.odd_of_ne_two hp_ne_two)) with h | h
  · rw [χ₄_nat_one_mod_four h, one_mul, legendreSym.quadratic_reciprocity_one_mod_four h hd2]
  · rw [χ₄_nat_three_mod_four h, legendreSym.quadratic_reciprocity_three_mod_four h hd4]
    ring

/-- `x² = −d` in characteristic `p` gives `x^(p−1) = (p / d)` (Euler's criterion). -/
lemma chiK_eq_pow_of_sq_eq_neg (hp_ne_two : p ≠ 2) {x : R} (hx : x ^ 2 = -d) :
    chiK d p = x ^ (p - 1) := by
  have h := congrArg (ZMod.castHom (dvd_refl p) R) (legendreSym.eq_pow p (-(d : ℤ)))
  rw [map_intCast, map_pow, map_intCast, legendreSym_neg_eq_chiK hp_ne_two] at h
  push_cast at h
  have h_half : p - 1 = 2 * (p / 2) := by
    have := Nat.odd_iff.1 (hp.1.odd_of_ne_two hp_ne_two); omega
  rw [h, h_half, pow_mul, hx]

/-- The `n`-th Frobenius sends `φ β` to the `x` with `2x − 1 = (p/d)^n φ(√−d)`. -/
lemma eq_map_betaK_pow_iff (hp_ne_two : p ≠ 2) (φ : 𝓞 (QuadField d) →+* R) (n : ℕ) (x : R) :
    x = φ (betaK d) ^ p ^ n ↔ 2 * x - 1 = chiK d p ^ n * φ (sqrtNegDInt d) := by
  set s := φ (sqrtNegDInt d) with hs
  have h_step : s ^ p = chiK d p * s := by
    rw [chiK_eq_pow_of_sq_eq_neg hp_ne_two (map_sqrtNegDInt_sq φ), ← hs, ← pow_succ,
      Nat.sub_add_cancel hp.1.one_le]
  have h_iter : ∀ m : ℕ, s ^ p ^ m = chiK d p ^ m * s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h_int : ((chiK d p : ℤ) : R) ^ p = chiK d p := by
        rw [← frobenius_def, map_intCast]
      rw [pow_succ p, pow_mul, ih, mul_pow, ← pow_mul, mul_comm m, pow_mul, h_int, h_step,
        ← mul_assoc, ← pow_succ]
  have h_beta : 2 * φ (betaK d) ^ p ^ n - 1 = s ^ p ^ n := by
    have h : s = 2 * φ (betaK d) - 1 := by rw [hs, map_sub, map_mul, map_one, map_ofNat]
    have h2 : (2 : R) ^ p ^ n = 2 := by
      rw [← iterateFrobenius_def, map_ofNat]
    rw [h, sub_pow_char_pow, mul_pow, h2, one_pow]
  have h_unit : IsUnit (2 : R) := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := fun h ↦
      hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1
        ((ZMod.natCast_eq_zero_iff 2 p).1 h))
    have h2 := (isUnit_iff_ne_zero.2 h).map (ZMod.castHom (dvd_refl p) R)
    rwa [map_natCast, Nat.cast_ofNat] at h2
  rw [← h_iter, ← h_beta, sub_left_inj, h_unit.mul_right_inj]

end QuadField

/-! ### The norm `q` and the values of the Legendre symbol -/

variable [Fact d.Prime]

/-- The number q: p² if (p/d) = −1, and p otherwise. -/
abbrev primeNorm : ℕ := if chiK d p = -1 then p ^ 2 else p

/-- `(p / d)` is `0` if `p = d`, and `±1` otherwise. -/
lemma chiK_cases (d p : ℕ) [hp : Fact p.Prime] [Fact d.Prime] :
    p = d ∧ chiK d p = 0 ∨ p ≠ d ∧ (chiK d p = 1 ∨ chiK d p = -1) := by
  rcases eq_or_ne p d with h | h
  · refine .inl ⟨h, ?_⟩
    subst h
    simp [chiK, ZMod.natCast_self]
  · exact .inr ⟨h, quadraticChar_dichotomy (prime_ne_zero d p h.symm)⟩

/-! ### Lifting the exponent at `2` -/

/-- Telescoping: `q^(m 2^(k+1)) − 1 = (q^m − 1)(q^m + 1) 2^k · odd` for odd `q`. -/
lemma exists_odd_pow_two_pow_sub_one {q : ℤ} (hq : Odd q) (m k : ℕ) :
    ∃ u : ℤ, Odd u ∧ q ^ (m * 2 ^ (k + 1)) - 1 = (q ^ m - 1) * (q ^ m + 1) * 2 ^ k * u := by
  induction k with
  | zero => exact ⟨1, odd_one, by rw [zero_add, pow_one, pow_mul]; ring⟩
  | succ k ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨j, hj⟩ : Odd (q ^ (m * 2 ^ k)) := hq.pow
    have h_two : q ^ (m * 2 ^ (k + 1)) + 1 = 2 * (2 * (j ^ 2 + j) + 1) := by
      rw [pow_succ 2, ← mul_assoc, pow_mul, hj]; ring
    refine ⟨u * (2 * (j ^ 2 + j) + 1), hu.mul (odd_two_mul_add_one _), ?_⟩
    have h_sq : q ^ (m * 2 ^ (k + 1 + 1)) - 1 =
        (q ^ (m * 2 ^ (k + 1)) - 1) * (q ^ (m * 2 ^ (k + 1)) + 1) := by
      rw [pow_succ 2 (k + 1), ← mul_assoc, pow_mul]; ring
    rw [h_sq, h, h_two]; ring

/-- If `q ^ o ≡ 1 mod 2 ^ (s + 1)` and `o ≠ 0`, then `2 ^ s` divides `(q - 1) o` or
`(q + 1) o`. -/
lemma two_pow_dvd_or_of_pow_eq_one {q : ℤ} {o s : ℕ} (ho : 0 < o)
    (h_pow : (q : ZMod (2 ^ (s + 1))) ^ o = 1) : 2 ^ s ∣ (q - 1) * o ∨ 2 ^ s ∣ (q + 1) * o := by
  have h_dvd : (2 : ℤ) ^ (s + 1) ∣ q ^ o - 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (q ^ o - 1) (2 ^ (s + 1))).1
      (by push_cast; rw [h_pow, sub_self])
    exact_mod_cast this
  have hq : Odd q := by
    by_contra h
    rw [Int.not_odd_iff_even] at h
    have h1 : Even (q ^ o) := h.pow_of_ne_zero ho.ne'
    have h2 : (2 : ℤ) ∣ q ^ o - 1 := (dvd_pow_self 2 (Nat.succ_ne_zero s)).trans h_dvd
    rw [even_iff_two_dvd] at h1
    omega
  have h_cancel {a b : ℤ} (hb : Odd b) (h : (2 : ℤ) ^ (s + 1) ∣ a * b) : 2 ^ (s + 1) ∣ a :=
    Int.prime_two.pow_dvd_of_dvd_mul_right _
      (fun h2 ↦ Int.not_odd_iff_even.2 (even_iff_two_dvd.2 h2) hb) h
  have h_down {a : ℤ} (h : (2 : ℤ) ^ (s + 1) ∣ a) : (2 : ℤ) ^ s ∣ a :=
    (pow_dvd_pow 2 s.le_succ).trans h
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ho.ne'
  have h_geo (a : ℤ) (ha : Odd a) : Odd (∑ i ∈ range m, a ^ i) := by
    have h_split : ∑ i ∈ range m, a ^ i = ∑ i ∈ range m, (a ^ i - 1) + (m : ℤ) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [h_split]
    exact (Finset.even_sum _ fun i _ ↦ ha.pow.sub_odd odd_one).add_odd (by exact_mod_cast hm)
  have h_minus : q ^ m - 1 = (q - 1) * ∑ i ∈ range m, q ^ i := by
    rw [mul_comm, geom_sum_mul]
  have h_plus : q ^ m + 1 = (q + 1) * ∑ i ∈ range m, (-q) ^ i := by
    have h := geom_sum_mul (-q) m
    rw [hm.neg_pow] at h
    linear_combination h
  rcases k with _ | k
  · rw [pow_zero, one_mul]
    rw [pow_zero, one_mul, h_minus] at h_dvd
    exact .inl (dvd_mul_of_dvd_left (h_down (h_cancel (h_geo q hq) h_dvd)) _)
  obtain ⟨u, hu, h_fac⟩ := exists_odd_pow_two_pow_sub_one hq m k
  rw [mul_comm (2 ^ (k + 1)), h_fac, h_minus, h_plus] at h_dvd
  have h_main : (2 : ℤ) ^ (s + 1) ∣ (q - 1) * (q + 1) * 2 ^ k :=
    h_cancel (((h_geo q hq).mul (h_geo (-q) hq.neg)).mul hu)
      (h_dvd.trans (dvd_of_eq (by ring)))
  have h_finish (x : ℤ) (h : (2 : ℤ) ^ (s + 1) ∣ x * 2 ^ (k + 1)) :
      (2 : ℤ) ^ s ∣ x * ((2 ^ (k + 1) * m : ℕ) : ℤ) := by
    refine (h_down h).trans ⟨m, ?_⟩
    push_cast; ring
  obtain ⟨j, hj⟩ := hq
  rcases Int.even_or_odd j with hj2 | hj2
  · have hw : Odd (j + 1) := hj2.add_one
    refine .inl (h_finish _ (h_cancel hw (h_main.trans (dvd_of_eq ?_))))
    rw [show q + 1 = 2 * (j + 1) by omega]; ring
  · refine .inr (h_finish _ (h_cancel hj2 (h_main.trans (dvd_of_eq ?_))))
    rw [show q - 1 = 2 * j by omega]; ring

/-- If `|q| > 1`, `o ≠ 0` and `q^o ≡ 1 mod 2^(s+1)`, then `2^s ≤ (|q| + 1)·o`: a lower bound for
the order of `q` modulo `2^(s+1)`. -/
lemma two_pow_le_of_pow_eq_one {q : ℤ} (hq_one : 1 < q.natAbs) {o s : ℕ} (ho : 0 < o)
    (h_pow : (q : ZMod (2 ^ (s + 1))) ^ o = 1) : 2 ^ s ≤ (q.natAbs + 1) * o := by
  have key (x : ℤ) (hx : x ≠ 0) (hx_le : x.natAbs ≤ q.natAbs + 1) (h : 2 ^ s ∣ x * o) :
      2 ^ s ≤ (q.natAbs + 1) * o := by
    have h_nat : 2 ^ s ∣ x.natAbs * o := by
      have := Int.natAbs_dvd_natAbs.2 h
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    exact (Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.2 hx) ho) h_nat).trans
      (Nat.mul_le_mul_right o hx_le)
  rcases two_pow_dvd_or_of_pow_eq_one ho h_pow with h | h
  · exact key _ (by omega) (by omega) h
  · exact key _ (by omega) (by omega) h

end New

end PrimesInK

/-! ## Decomposition of rational primes in K -/

section QuadFieldSplitting

open NumberField Ideal IsDedekindDomain HeightOneSpectrum

attribute [local instance] Ideal.Quotient.field

namespace New.QuadField

variable {d p : ℕ} [Fact (d % 4 = 3)] [hp : Fact p.Prime] (w : FinPlace (QuadField d))

/-- A place above `p` has `p` elements in its residue field iff `β` is congruent to a rational
integer. -/
lemma q_eq_iff_exists_int (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) [Fact d.Prime] :
    w.q = p ↔ ∃ r : ℤ, betaK d - r ∈ w.asIdeal := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  have := w.charP_quotient hw
  have : NeZero p := ⟨hp.1.ne_zero⟩
  set π := Ideal.Quotient.mk w.asIdeal with hπ
  set ι : ZMod p →+* 𝓞 (QuadField d) ⧸ w.asIdeal := ZMod.castHom (dvd_refl p) _ with hι
  have h_card : Nat.card (𝓞 (QuadField d) ⧸ w.asIdeal) = w.q := by
    rw [FinPlace.q, absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 (QuadField d) ⧸ w.asIdeal) :=
    Nat.finite_of_card_ne_zero (h_card ▸ w.q_pos.ne')
  have h_mem (r : ℤ) : betaK d - r ∈ w.asIdeal ↔ π (betaK d) = r := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← hπ, map_sub, map_intCast, sub_eq_zero]
  constructor
  · intro hq
    have h_bij : Function.Bijective ι :=
      (Nat.bijective_iff_injective_and_card ι).2 ⟨ι.injective, by rw [Nat.card_zmod, h_card, hq]⟩
    obtain ⟨a, ha⟩ := h_bij.2 (π (betaK d))
    obtain ⟨r, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨r, (h_mem r).2 (by rw [← ha, map_intCast])⟩
  · rintro ⟨r, hr⟩
    have h_surj : Function.Surjective ι := fun z ↦ by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, b, rfl⟩ := exists_int_coords d y
      refine ⟨(a + b * r : ℤ), ?_⟩
      rw [map_intCast, ← hπ, map_add, map_mul, map_intCast, map_intCast, (h_mem r).1 hr]
      push_cast; ring
    have h_le : w.q ≤ p := by
      rw [← h_card, ← Nat.card_zmod p]
      exact Nat.card_le_card_of_surjective _ h_surj
    have h_ge : p ≤ w.q := by
      rw [← h_card, ← Nat.card_zmod p]
      exact Nat.card_le_card_of_injective _ ι.injective
    exact le_antisymm h_le h_ge

/-- For a prime `d ≡ 7 mod 8` and `w` above `p`, the norm of `w` is `p` iff `(p / d) ≠ -1`:
the form `r² − r + (d+1)/4` has a zero mod `p` iff `−d` is a square mod `p`. -/
lemma q_eq_iff_chiK_ne_neg_one (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) [PrimeSevenModEight d] :
    w.q = p ↔ chiK d p ≠ -1 := by
  have h_mod : d % 8 = 7 := PrimeSevenModEight.mod_eight
  set c : ℕ := (d + 1) / 4 with hc
  have h4c : 4 * c = d + 1 := by omega
  have h_norm (r : ℤ) : (betaK d - r) * ((1 - r : ℤ) - betaK d) =
      ((r ^ 2 - r + c : ℤ) : 𝓞 (QuadField d)) := by
    have h := betaK_mul_one_sub d
    rw [← hc] at h
    push_cast
    linear_combination h
  have h_int (n : ℤ) : (n : 𝓞 (QuadField d)) ∈ w.asIdeal ↔ (p : ℤ) ∣ n := by
    have := w.charP_quotient hw
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast, CharP.intCast_eq_zero_iff _ p]
  have h_root : (∃ r : ℤ, betaK d - r ∈ w.asIdeal) ↔ ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - r + c := by
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, (h_int _).1 (h_norm r ▸ w.asIdeal.mul_mem_right _ hr)⟩
    · rintro ⟨r, hr⟩
      have h := (h_int _).2 hr
      rw [← h_norm r] at h
      rcases w.isPrime.mem_or_mem h with h1 | h1
      · exact ⟨r, h1⟩
      · exact ⟨1 - r, by simpa using w.asIdeal.neg_mem h1⟩
  rw [q_eq_iff_exists_int w hw, h_root]
  rcases eq_or_ne p 2 with rfl | hp2
  · have h_two : chiK d 2 = 1 := chiK_two
    have h_even : (2 : ℤ) ∣ (c : ℤ) := by omega
    exact iff_of_true ⟨0, by simpa using h_even⟩ (by rw [Nat.cast_ofNat, h_two]; decide)
  have h_four : (4 : ZMod p) * c = d + 1 := by exact_mod_cast congrArg (Nat.cast (R := ZMod p)) h4c
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod p) ≠ 0 := fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1
        ((ZMod.natCast_eq_zero_iff 2 p).1 h))
    simpa using h
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h_sq : (∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - r + c) ↔ IsSquare ((-(d : ℤ) : ℤ) : ZMod p) := by
    push_cast
    constructor
    · rintro ⟨r, hr⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hr
      push_cast at hr
      exact ⟨2 * r - 1, by linear_combination (-4 : ZMod p) * hr + h_four⟩
    · rintro ⟨y, hy⟩
      obtain ⟨r, hr⟩ := ZMod.intCast_surjective ((y + 1) / 2)
      have h2r : (2 : ZMod p) * r = y + 1 := by rw [hr, mul_div_cancel₀ _ h2]
      refine ⟨r, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      refine (mul_eq_zero.1 (?_ : (4 : ZMod p) * ((r : ZMod p) ^ 2 - r + c) = 0)).resolve_left h4
      linear_combination (2 * (r : ZMod p) - 1 + y) * h2r - hy + h_four
  rw [h_sq, ← legendreSym_neg_eq_chiK hp2, Ne, legendreSym.eq_neg_one_iff, not_not]

/-- `p` is inert, `(p) = w` with norm `p²`, or `(p) = w J` with both norms `p`. -/
lemma span_eq_or_exists_span_eq_mul (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) :
    (span {(p : 𝓞 (QuadField d))} = w.asIdeal ∧ w.q = p ^ 2) ∨
      ∃ J : FinPlace (QuadField d),
        span {(p : 𝓞 (QuadField d))} = w.asIdeal * J.asIdeal ∧ w.q = p ∧ J.q = p := by
  obtain ⟨J, hJ⟩ : w.asIdeal ∣ span {(p : 𝓞 (QuadField d))} :=
    Ideal.dvd_iff_le.2 ((span_singleton_le_iff_mem _).2 hw)
  have h_total : absNorm (span {(p : 𝓞 (QuadField d))}) = p ^ 2 := by
    rw [absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two]
  have h_mul : w.q * absNorm J = p ^ 2 := by rw [FinPlace.q, ← map_mul, ← hJ, h_total]
  obtain ⟨k, hk, h_q⟩ := (Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ h_mul)
  interval_cases k
  · exact absurd (h_q.trans (pow_zero p)) w.one_lt_q.ne'
  · rw [pow_one] at h_q
    have h_J : absNorm J = p := by
      rw [h_q, sq] at h_mul
      exact Nat.eq_of_mul_eq_mul_left hp.1.pos h_mul
    have h_irr : Irreducible (absNorm J) := h_J ▸ (Nat.irreducible_iff_nat_prime p).2 hp.1
    have h_prime : Prime J := (irreducible_of_irreducible_absNorm h_irr).prime
    exact .inr ⟨ofPrime h_prime, hJ, h_q, h_J⟩
  · have h_J : absNorm J = 1 := by
      rw [h_q] at h_mul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.1.pos 2) (h_mul.trans (mul_one _).symm)
    rw [absNorm_eq_one_iff] at h_J
    exact .inl ⟨by rw [hJ, h_J, Ideal.mul_top], h_q⟩

/-- The places over `p` are exactly `w` and some `J`. -/
lemma prime_inert_or_eq_mul (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) :
    ∃ J : FinPlace (QuadField d),
      (∀ u : FinPlace (QuadField d), (p : 𝓞 (QuadField d)) ∈ u.asIdeal ↔ u = w ∨ u = J) ∧
      (w = J ∧ w.q = p ^ 2 ∨
        w.q = p ∧ J.q = p ∧ span {(p : 𝓞 (QuadField d))} = w.asIdeal * J.asIdeal) := by
  rcases span_eq_or_exists_span_eq_mul w hw with ⟨h_span, h_w⟩ | ⟨J, h_span, h_w, h_J⟩
  · exact ⟨w, fun u ↦ by rw [or_self, w.mem_asIdeal_iff_of_span_eq h_span], .inl ⟨rfl, h_w⟩⟩
  · exact ⟨J, fun u ↦ w.mem_asIdeal_iff_of_span_eq_mul h_span u, .inr ⟨h_w, h_J, h_span⟩⟩

end New.QuadField

end QuadFieldSplitting

end
