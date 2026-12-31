import New.Determinant.Twist.LongForms
import New.Reduction.ShortAndEnough
import New.Reduction.PrimeSums

/-!
# The main inequality, as a squeeze of a Gram determinant

Model: a family `y₁, …, yₙ` of target forms is a family of vectors in a coordinate space `ℂ^N`, and
its squared covolume is the volume of the parallelepiped it spans, `det (⟨yᵢ, yⱼ⟩)`. The main
inequality squeezes `log det Gram(y)` between two explicit bounds:

* **above** (Hadamard): `log det Gram(y) ≤ ∑ᵢ log ‖yᵢ‖²`, each `‖yᵢ‖²` bounded by the short-form
  bound of Theorem A (a), i.e. `n · (main - m rem + loss)`;
* **below** (integrality): a determinant with denominators dividing `∏ l^{2 δ_l}` is `≥ ∏ l^{-2δ_l}`,
  i.e. `log det Gram(y) ≥ dim · (main - 3 loss) - 2 · (index)` (Theorem C, with the index of
  Theorem A (b)/B).

The main amount `main` is the same on both sides and cancels, leaving
`m · rem ≤ f a log⁵ b`. Everything is real inequalities between logarithms of determinants (volumes)
and integers; the one-variable calculus is `log` monotonic and concave estimates.

Notions from `Data P`: scales `x, x₁, b` (`D.logB = log b`), `a = x b`, number of lifts `D.m`,
places `D.Φ`, `D.aPlaces`, `D.bPlaces`, `D.targetDim`, `D.errorUnit = f a log³ b`; Theorems A, B, C
are `span_short_integralRamified_eq_top`, `indexLe_normalizedPoincare`, `enough_forms`,
`integral_forms_long`.

## Relation to the literature

Hadamard's inequality and the integrality lower bound for lattice covolumes are the classical
geometry of numbers (Cassels, An Introduction to the Geometry of Numbers; Bost, 2001; Laurent, 1994).
Earlier bounds for sums over primes by size against divisibility: Pritsker (2005), Granville–Stark
(2000), Bombieri (1973), van Frankenhuijsen (2008).
-/

namespace New

open Real Finset Data Module Submodule Matrix

/-! ### Gram determinant as a volume -/

/-- The Gram matrix `(⟨yᵢ, yⱼ⟩)` of `n` vectors in `ℂ^N`. -/
def gramMat {n N : ℕ} (y : Fin n → EuclideanSpace ℂ (Fin N)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ inner ℂ (y i) (y j)

/-- The squared `n`-volume of the parallelepiped spanned by `y`: `det` of the Gram matrix (real). -/
def sqVolume {n N : ℕ} (y : Fin n → EuclideanSpace ℂ (Fin N)) : ℝ := (gramMat y).det.re

/-- **Hadamard's inequality**: the squared volume of a parallelepiped is at most the product of the
squared lengths of its edges, `det Gram(y) ≤ ∏ ‖yᵢ‖²`. -/
theorem sqVolume_le_prod_normSq {n N : ℕ} (y : Fin n → EuclideanSpace ℂ (Fin N)) :
    sqVolume y ≤ ∏ i, ‖y i‖ ^ 2 := by
  -- Gram–Schmidt: the volume is the product of the norms of the orthogonal components, each at
  -- most `‖yᵢ‖`; equivalently `det` of a positive semidefinite matrix is at most the product of its
  -- diagonal (Fischer's inequality).
  sorry

/-- Logarithmic Hadamard: for independent `y`, `log (squared volume) ≤ ∑ᵢ log ‖yᵢ‖²`. -/
theorem log_sqVolume_le_sum {n N : ℕ} (y : Fin n → EuclideanSpace ℂ (Fin N))
    (hy : LinearIndependent ℂ y) :
    log (sqVolume y) ≤ ∑ i, log (‖y i‖ ^ 2) := by
  have hpos : 0 < sqVolume y := by
    -- Gram matrix of independent vectors is positive definite.
    sorry
  have hnorm : ∀ i, 0 < ‖y i‖ ^ 2 := fun i ↦ by
    have := hy.ne_zero i
    positivity
  rw [← log_prod _ _ fun i _ ↦ (hnorm i).ne']
  exact log_le_log hpos (sqVolume_le_prod_normSq y)

/-- **Integrality lower bound** (the smallest case of Theorem C): a positive volume that becomes an
integer after multiplication by a positive integer `M` (the product of the denominators) satisfies
`log vol ≥ - log M`. This is the fact that a nonzero integer has absolute value `≥ 1`. -/
lemma neg_log_le_log_of_mul_nat {v : ℝ} (hv : 0 < v) {M k : ℕ} (hM : 0 < M) (hk : 0 < k)
    (h : v * M = k) : -log M ≤ log v := by
  have h1 : (1 : ℝ) ≤ v * M := by rw [h]; exact_mod_cast hk
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : log 1 ≤ log (v * M) := log_le_log one_pos h1
  rw [log_mul hv.ne' hM'.ne'] at this
  simp at this
  linarith

/-- The divisibility form: if `v · ∏ l^{e_l}` is a positive integer, then
`log v ≥ -∑ e_l log l` (integrality gives `-2 δ_l log l` summed over primes). -/
lemma neg_sum_log_le_log_of_mul_prod_nat {v : ℝ} (hv : 0 < v) (S : Finset ℕ) (e : ℕ → ℕ)
    (hS : ∀ l ∈ S, l.Prime) {k : ℕ} (hk : 0 < k) (h : v * ∏ l ∈ S, (l : ℝ) ^ e l = k) :
    -∑ l ∈ S, (e l : ℝ) * log l ≤ log v := by
  have hM : 0 < ∏ l ∈ S, l ^ e l := prod_pos fun l hl ↦ pow_pos (hS l hl).pos _
  have := neg_log_le_log_of_mul_nat hv hM hk (by simpa using h)
  rw [Nat.cast_prod] at this
  simpa [log_prod, log_pow, (hS _ ‹_›).ne_zero] using this

/-- The squeeze, as real arithmetic. If `n ≤ dim` and
`dim (main - 3 loss) ≤ n (main - mrem + loss) + 2 dim idx` (lower bound ≤ Hadamard upper bound) and
`0 ≤ main + loss`, then `n · mrem ≤ dim · (4 loss + 2 idx)`: the common main amount cancels. -/
lemma squeeze_arith {n dim main mrem loss idx : ℝ} (hn : n ≤ dim) (hmain : 0 ≤ main + loss)
    (h_long : dim * (main - 3 * loss) ≤ n * (main - mrem + loss) + 2 * (dim * idx)) :
    n * mrem ≤ dim * (4 * loss + 2 * idx) := by
  have h_main : n * (main + loss) ≤ dim * (main + loss) := mul_le_mul_of_nonneg_right hn hmain
  linarith [h_long, h_main]

/-- The error terms of the main inequality are of smaller order than `f a log⁵ b`:
with `ℓ = log (1 + 2 b²) ≤ 3 log b` and `L = log b ≥ 128`,
`2 (4 f a L⁴ + 2 · 10 ℓ · f a L³) = f a L³ (8 L + 40 ℓ) ≤ 128 f a L⁴ ≤ f a L⁵`. -/
lemma Data.abs_two_mul_err_le {P : Parameters} (D : Data P) :
    |2 * (4 * (D.f * D.a * D.logB ^ 4) +
        2 * (10 * log (1 + 2 * D.b ^ 2) * D.errorUnit))| ≤ D.f * D.a * D.logB ^ 5 := by
  have hF : 0 < (D.f : ℝ) * D.a := mul_pos D.f_pos D.a_pos
  have hL := D.logB_pos
  have hL128 : (128 : ℝ) ≤ D.logB := by linarith [D.logB_big]
  have hℓ0 : 0 ≤ log (1 + 2 * D.b ^ 2) :=
    Real.log_nonneg (by nlinarith [D.two_lt_b, sq_nonneg D.b])
  have hℓ := D.log_one_add_two_mul_b_sq_le
  have hFL3 : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 3 := by positivity
  have hEU : D.errorUnit = D.f * D.a * D.logB ^ 3 := rfl
  rw [hEU, abs_of_nonneg (by positivity)]
  calc 2 * (4 * (D.f * D.a * D.logB ^ 4) + 2 * (10 * log (1 + 2 * D.b ^ 2) * (D.f * D.a * D.logB ^ 3)))
      = (D.f * D.a * D.logB ^ 3) * (8 * D.logB + 40 * log (1 + 2 * D.b ^ 2)) := by ring
    _ ≤ (D.f * D.a * D.logB ^ 3) * (8 * D.logB + 40 * (3 * D.logB)) := by gcongr
    _ = (D.f * D.a * D.logB ^ 4) * 128 := by ring
    _ ≤ (D.f * D.a * D.logB ^ 4) * D.logB := by gcongr
    _ = D.f * D.a * D.logB ^ 5 := by ring

/-- **Main inequality.** For the data `D` we have `m rem ≤ f a log⁵ b`.

The parameters `P` are a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. The scales are
integers with `(log b) ^ 100 ≤ x`, `x ^ 10⁶ ≤ x₁`, `x₁ ^ 10⁶ ≤ b` and
`log log b ≥ 10¹² P.constantBound`. -/
theorem star_inequality {P : Parameters} (D : Data P) :
    D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 := by
  -- Choose many independent images of short integral forms (a family `y` in `ℂ^{Coord}`), bound the
  -- log of its Gram determinant from above (Hadamard, `h_cov`) and its index from above
  -- (`h_index`), and compare with the integrality lower bound `integral_forms_long`.
  obtain ⟨h_dim_pos, t, ht_card, h_fill⟩ : 0 < D.targetDim ∧ ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ g ∈ t, (D.normalizedPoincare g).range) :=
    D.enough_forms
  let loss : ℝ := D.f * D.a * D.logB ^ 4
  let logNormSq : ℝ := D.mainAmount - D.m * D.totalRemainder + loss
  let indexPerDim : ℝ := 10 * log (1 + 2 * D.b ^ 2) * D.errorUnit
  let short : Set D.ramifiedSourceForms :=
    {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare g φ)).normSqAt σ ≤ exp logNormSq}
  have h_span : span ℂ short = ⊤ := D.span_short_integralRamified_eq_top
  -- The family: among the forms `D.normalizedPoincare g φ` with `g ∈ t` and `φ` short, a basis of
  -- their span.
  obtain ⟨n, y, h_indep, h_many, hy⟩ : ∃ (n : ℕ) (y : Fin n → D.targetForms),
      LinearIndependent ℂ y ∧ (1 - 4 / D.b ^ 2) * D.targetDim ≤ n ∧
      ∀ i : Fin n, ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' short := by
    let images : Set D.targetForms := ⋃ g ∈ t, D.normalizedPoincare g '' short
    have span_eq : span ℂ images = ⨆ g ∈ t, (D.normalizedPoincare g).range := by
      simp only [images, span_iUnion₂, span_image, h_span, Submodule.map_top]
    obtain ⟨y, hy_mem, -, h_indep⟩ := exists_fun_fin_finrank_span_eq ℂ images
    refine ⟨finrank ℂ (span ℂ images), y, h_indep, by rwa [span_eq], fun i ↦ ?_⟩
    simpa only [images, Set.mem_iUnion, exists_prop] using hy_mem i
  have hn_le : (n : ℝ) ≤ D.targetDim := by simpa using h_indep.fintype_card_le_finrank
  -- Covolume: each form has squared length at most `exp logNormSq`.
  have h_cov : D.targetLattice.CovolumeLe y (n * logNormSq) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun i σ ↦ ?_
    obtain ⟨g, -, φ, ⟨-, hφ_short⟩, hφ_eq⟩ := hy i
    rw [normSqAt_targetLattice, ← hφ_eq]
    exact hφ_short g σ
  -- Index: each translate in `t` contributes `2 · errorUnit` per dimension of the source.
  have h_index : D.targetLattice.IndexLe y (D.targetDim * indexPerDim) := by
    have h_errorUnit_nonneg : 0 ≤ D.errorUnit := D.errorUnit_pos.le
    have hy_int (i : Fin n) : ∃ g ∈ t, y i ∈ D.normalizedPoincare g '' D.integralRamified := by
      obtain ⟨g, hg, φ, ⟨hφ_int, -⟩, hφ_eq⟩ := hy i
      exact ⟨g, hg, φ, hφ_int, hφ_eq⟩
    refine (D.indexLe_normalizedPoincare t hy_int).mono ?_
    calc #t * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)
        ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) * (2 * D.errorUnit) := by grw [ht_card]
      _ = D.targetDim * indexPerDim := by ring
  -- Comparison: as `mainAmount + loss ≥ 0` and `n ≤ targetDim`, the terms `targetDim · mainAmount`
  -- cancel.
  have h_long :
      D.targetDim * (D.mainAmount - 3 * loss) ≤ n * logNormSq + 2 * (D.targetDim * indexPerDim) :=
    integral_forms_long h_indep h_many h_index h_cov
  have h_loss_pos : 0 < loss :=
    mul_pos (mul_pos D.f_pos D.a_pos) (pow_pos D.logB_pos 4)
  -- The squeeze: lower bound `integral_forms_long` ≤ Hadamard upper bound; `main` cancels.
  let err : ℝ := 4 * loss + 2 * indexPerDim
  have h_both : n * (D.m * D.totalRemainder) ≤ D.targetDim * err :=
    squeeze_arith hn_le (add_nonneg D.mainAmount_nonneg h_loss_pos.le)
      (by simpa only [logNormSq] using h_long)
  -- Divide by `n ≥ targetDim / 2 > 0`.
  have h_half : (D.targetDim : ℝ) ≤ n * 2 := by
    have h_share : 4 / D.b ^ 2 ≤ 2⁻¹ := D.four_div_b_sq_le_half
    calc (D.targetDim : ℝ) = (1 - 2⁻¹) * D.targetDim * 2 := by ring
      _ ≤ (1 - 4 / D.b ^ 2) * D.targetDim * 2 := by grw [h_share]
      _ ≤ n * 2 := by grw [h_many]
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_left ((Nat.cast_pos.2 h_dim_pos).trans_le h_half) zero_le_two
  -- The errors are of smaller order than `f a log⁵ b`.
  have h_err : |2 * err| ≤ D.f * D.a * D.logB ^ 5 := D.abs_two_mul_err_le
  refine le_of_mul_le_mul_left ?_ hn_pos
  calc n * (D.m * D.totalRemainder) ≤ D.targetDim * |err| := by grw [h_both, ← le_abs_self]
    _ ≤ n * 2 * |err| := by grw [h_half]
    _ = n * |2 * err| := by rw [abs_mul, Nat.abs_ofNat, mul_assoc]
    _ ≤ n * (D.f * D.a * D.logB ^ 5) := by grw [h_err]

end New
