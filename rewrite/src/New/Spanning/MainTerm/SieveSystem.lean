import Lib.General.Groups.BesselGroups
import Lib.General.Measure.IntegralOperators

/-!
# Sieve systems: chains of kernels, each the integral of the next over one variable

`New.SieveSystem` asks for kernels `J 0, …, J (n + 1)` on pairs of sequences with
`J i p q = ∫ J (i + 1) (p with c at i) (q with c at i) dc`, a Fourier bound for the same integral
against `ψ (ξ c)`, and a positive semidefinite continuous top kernel.

* Products of systems are product integrals (Fubini); the top kernels multiply by a Gram argument.
* The sum of `J (i + 1)` over all pairs from a finite family is nonnegative (value of a Gram matrix
  at `(1, …, 1)`, then integrate) and lower semicontinuous (continuity, then Fatou).
-/

noncomputable section

open MeasureTheory Finset Function Matrix ComplexOrder Filter Topology
open scoped ENNReal

namespace New

/-! ### The two explicit weights -/

/-- The gain at the ratio `r`: the function `r ^ k * min 1 r ^ 6`. -/
def dampedPower (k : ℕ) (r : ℝ) : ℝ := r ^ k * min 1 r ^ 6

lemma dampedPower_nonneg (k : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ dampedPower k r :=
  mul_nonneg (pow_nonneg hr _) (pow_nonneg (le_min zero_le_one hr) _)

lemma dampedPower_le_pow (k : ℕ) {r : ℝ} (hr : 0 ≤ r) : dampedPower k r ≤ r ^ k :=
  mul_le_of_le_one_right (pow_nonneg hr _)
    (pow_le_one₀ (le_min zero_le_one hr) (min_le_left _ _))

/-- The weight of a head `p` (with entries in `ℂˣ`) of length `i` at a real place. It is zero unless
the partial products `δ = p 0 * ⋯ * p l`, `l < i`, have modulus at most `R`, and then it is the
product of the numbers `max 1 ‖δ‖⁻¹ ^ K`. -/
def headWeight (R : ℝ) (K i : ℕ) (p : ℕ → ℂˣ) : ℝ :=
  ∏ l ∈ range i,
    let δ : ℂ := ∏ a ∈ range (l + 1), (p a : ℂ)
    if ‖δ‖ ≤ R then max 1 ‖δ‖⁻¹ ^ K else 0

lemma headWeight_nonneg (R : ℝ) (K i : ℕ) (p : ℕ → ℂˣ) : 0 ≤ headWeight R K i p :=
  prod_nonneg fun _ _ ↦ ite_nonneg (by positivity) le_rfl

/-- One more entry multiplies the weight by the factor of the new partial product. -/
lemma headWeight_succ (R : ℝ) (K i : ℕ) (p : ℕ → ℂˣ) :
    headWeight R K (i + 1) p = headWeight R K i p *
      (if ‖∏ a ∈ range (i + 1), (p a : ℂ)‖ ≤ R then
        max 1 ‖∏ a ∈ range (i + 1), (p a : ℂ)‖⁻¹ ^ K else 0) :=
  prod_range_succ _ i

/-! ### The axioms -/

variable {C U τ : Type} [CommRing C] [MeasureSpace C] [TopologicalSpace U] [Fintype τ]

/-- The axioms of the sieve at a place or a product of places: `C` is a ring with a measure, `u c`
is the entry given by `c ∈ C`, and `ι` maps entries back to `C` (in the applications `x ↦ x⁻¹`,
times a constant at the finite places). The forms `J i p q`, `i ≤ n + 1`, pair two sequences of
entries, called heads, with weights `Λ i p`. The field `integrable_and_integral_update` makes each
form but the top one the integral of the next over a common entry, and bounds the same integral
twisted by `ψ (ξ * c)` at a unit `ξ` in terms of the decay `β ξ`. The top form `J (n + 1)` is
continuous, and positive semidefinite on heads with a common entry at position `n`. The bottom form
`J 0` has modulus at most `En`. -/
structure SieveSystem (u : C → U) (ι : U → C) (n : ℕ) (J : ℕ → (ℕ → U) → (ℕ → U) → ℂ) (ψ : C → ℂ)
    (En : ℝ) (Λ : ℕ → (ℕ → U) → ℝ) (β : C → ℝ) : Prop where
  /-- The function `ψ` takes the value `1` at `0`. -/
  psi_zero : ψ 0 = 1
  /-- For `i ≤ n`, give both heads the entry `u c` at position `i`. Then `ψ (ξ * c)` times the form
  `J (i + 1)` is integrable in `c`; its integral is `J i p q` if `ξ = 0`, and has modulus at most
  `β ξ * (Λ i p * Λ i q)` if `ξ` is a unit. -/
  integrable_and_integral_update (i : ℕ) (p q : ℕ → U) (ξ : C) :
      i ≤ n →
      let f (c : C) : ℂ := ψ (ξ * c) * J (i + 1) (update p i (u c)) (update q i (u c))
      Integrable f ∧
      (ξ = 0 → ∫ c : C, f c = J i p q) ∧
      (IsUnit ξ → ‖∫ c : C, f c‖ ≤ β ξ * (Λ i p * Λ i q))
  /-- The top form `J (n + 1)` is a positive semidefinite kernel on heads with the same entry at
  position `n`. -/
  posSemidef {κ : Type} [Fintype κ] (a : κ → ℕ → U) (t : U) :
      (∀ i : κ, a i n = t) → (Matrix.of fun i j : κ ↦ J (n + 1) (a i) (a j)).PosSemidef
  /-- The top form `J (n + 1)` is jointly continuous. -/
  continuous : Continuous (J (n + 1)).uncurry
  /-- The bottom form `J 0` has modulus at most `En`. -/
  norm_bot_le (p q : ℕ → U) : ‖J 0 p q‖ ≤ En
  /-- For `i < n`, if `ξ = ι (p i) - ι (q i)` is a unit, then `J (i + 1) p q` has modulus at most
  `β ξ * (Λ (i + 1) p * Λ (i + 1) q)`. -/
  norm_le_of_isUnit_sub (i : ℕ) (p q : ℕ → U) :
      i < n →
      let ξ : C := ι (p i) - ι (q i)
      IsUnit ξ → ‖J (i + 1) p q‖ ≤ β ξ * (Λ (i + 1) p * Λ (i + 1) q)

variable {u : C → U} {ι : U → C} {n : ℕ} {J : ℕ → (ℕ → U) → (ℕ → U) → ℂ} {ψ : C → ℂ} {B₀ : ℝ}
  {Λ : ℕ → (ℕ → U) → ℝ} {β : C → ℝ}

/-! ### Tools for products -/

/-- Bounds on the norms of finitely many complex factors `f v` and of one more factor `a` multiply
to a bound on the norm of their product. -/
lemma norm_prod_mul_le_prod_mul {f : τ → ℂ} {g : τ → ℝ} {a : ℂ} {b : ℝ}
    (hf : ∀ v : τ, ‖f v‖ ≤ g v) (ha : ‖a‖ ≤ b) : ‖(∏ v : τ, f v) * a‖ ≤ (∏ v : τ, g v) * b := by
  have h_prod : ∏ v, ‖f v‖ ≤ ∏ v, g v :=
    Finset.prod_le_prod₀ (fun v _ ↦ norm_nonneg _) fun v _ ↦ hf v
  rw [norm_mul, norm_prod]
  exact mul_le_mul h_prod ha (norm_nonneg _) ((prod_nonneg fun v _ ↦ norm_nonneg _).trans h_prod)

open scoped MatrixOrder in
/-- The entrywise product of two positive semidefinite kernels is positive semidefinite. With
`B = S * S` (`S` the hermitian square root), `B i j = ∑ k, conj (S k i) * S k j`, so the product is
the sum over `k` of the form `A` evaluated on the vectors multiplied by the `k`-th row of `S`. -/
lemma posSemidef_mul_entrywise {κ : Type} [Fintype κ] {A B : κ → κ → ℂ}
    (hA : (Matrix.of A).PosSemidef) (hB : (Matrix.of B).PosSemidef) :
    (Matrix.of fun i j : κ ↦ A i j * B i j).PosSemidef := by
  classical
  set S : Matrix κ κ ℂ := CFC.sqrt (Matrix.of B) with hS_def
  have hS : Sᴴ = S := (CFC.sqrt_nonneg (Matrix.of B)).posSemidef.isHermitian.eq
  have hSS : S * S = Matrix.of B := CFC.sqrt_mul_sqrt_self (Matrix.of B) hB.nonneg
  have h_star (k i : κ) : star (S k i) = S i k := by rw [← conjTranspose_apply, hS]
  have h_gram (i j : κ) : B i j = ∑ k, S i k * S k j := by
    rw [← mul_apply, hSS, of_apply]
  have h_sum : (Matrix.of fun i j : κ ↦ A i j * B i j) =
      ∑ k : κ, (diagonal (S k))ᴴ * Matrix.of A * diagonal (S k) := by
    ext i j
    rw [Matrix.sum_apply]
    simp only [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply, of_apply, h_star]
    rw [h_gram, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [h_sum]
  exact posSemidef_sum _ fun k _ ↦ hA.conjTranspose_mul_mul_same _

/-- Schur's product theorem for finitely many kernels: the entrywise product of positive
semidefinite kernels `A v` over `v ∈ s` and `B` is positive semidefinite. -/
lemma posSemidef_prod_mul {σ κ : Type} [Fintype κ] {A : σ → κ → κ → ℂ} {B : κ → κ → ℂ}
    (hA : ∀ v : σ, (Matrix.of (A v)).PosSemidef) (hB : (Matrix.of B).PosSemidef) (s : Finset σ) :
    (Matrix.of fun i j : κ ↦ (∏ v ∈ s, A v i j) * B i j).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [prod_empty, one_mul] using hB
  | insert v s hv ih =>
    simp only [prod_insert hv, mul_assoc]
    exact posSemidef_mul_entrywise (hA v) ih

/-- Fubini for a separated integrand `(∏ v, g v (z v)) * h c` on `ℂ^τ × C`. -/
lemma integrable_and_integral_prod_mul_snd [SFinite (volume : Measure C)] {g : τ → ℂ → ℂ}
    {h : C → ℂ} (hg : ∀ v, Integrable (g v)) (hh : Integrable h) :
    Integrable (fun x : (τ → ℂ) × C ↦ (∏ v, g v (x.1 v)) * h x.2) ∧
      ∫ x : (τ → ℂ) × C, (∏ v, g v (x.1 v)) * h x.2 = (∏ v, ∫ z, g v z) * ∫ c, h c := by
  have h_pi : Integrable fun z : τ → ℂ ↦ ∏ v, g v (z v) := Integrable.fintype_prod hg
  rw [Measure.volume_eq_prod]
  refine ⟨h_pi.mul_prod hh, ?_⟩
  rw [integral_prod_mul (fun z : τ → ℂ ↦ ∏ v, g v (z v)) h,
    integral_fintype_prod_volume_eq_prod]

/-- The component at the complex factor `v` of a head `p` with entries in `(τ → ℂˣ) × U`: the
sequence `k ↦ (p k).1 v`. -/
def headAt (v : τ) (p : ℕ → (τ → ℂˣ) × U) : ℕ → ℂˣ := (fun y : (τ → ℂˣ) × U ↦ y.1 v) ∘ p

omit [TopologicalSpace U] [Fintype τ] in
lemma headAt_update (v : τ) (p : ℕ → (τ → ℂˣ) × U) (i : ℕ) (y : (τ → ℂˣ) × U) :
    headAt v (update p i y) = update (headAt v p) i (y.1 v) :=
  comp_update (fun y : (τ → ℂˣ) × U ↦ y.1 v) p i y

lemma continuous_headAt (v : τ) : Continuous (headAt (U := U) v) :=
  continuous_pi fun k ↦ (continuous_apply v).comp (continuous_fst.comp (continuous_apply k))

/-! ### One system: the recursion -/

/-- For `i ≤ n`, give both heads the entry `u c` at position `i`. Then `ψ (ξ * c)` times the form
`J (i + 1)` is integrable in `c`. -/
lemma SieveSystem.integrable_mul_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (p q : ℕ → U) (ξ : C) :
    Integrable fun c : C ↦ ψ (ξ * c) * J (i + 1) (update p i (u c)) (update q i (u c)) :=
  (K.integrable_and_integral_update i p q ξ hi).1

/-- For `i ≤ n`, the form `J (i + 1)` is integrable in a common entry `u c` at position `i`. -/
lemma SieveSystem.integrable_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (p q : ℕ → U) : Integrable fun c : C ↦ J (i + 1) (update p i (u c)) (update q i (u c)) := by
  simpa only [zero_mul, K.psi_zero, one_mul] using K.integrable_mul_update hi p q 0

/-- The recursion: for `i ≤ n`, the form `J i` is the integral of `J (i + 1)` over a common entry
`u c` at position `i`. -/
lemma SieveSystem.integral_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (p q : ℕ → U) : ∫ c : C, J (i + 1) (update p i (u c)) (update q i (u c)) = J i p q := by
  have h := (K.integrable_and_integral_update i p q 0 hi).2.1 rfl
  simpa only [zero_mul, K.psi_zero, one_mul] using h

/-- For `i ≤ n` and a unit `ξ`, the integral of `J (i + 1)` over a common entry `u c` at position
`i`, twisted by `ψ (ξ * c)`, has modulus at most `β ξ * (Λ i p * Λ i q)`. -/
lemma SieveSystem.norm_integral_mul_update_le (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ}
    (hi : i ≤ n) (p q : ℕ → U) {ξ : C} (hξ : IsUnit ξ) :
    ‖∫ c : C, ψ (ξ * c) * J (i + 1) (update p i (u c)) (update q i (u c))‖ ≤
      β ξ * (Λ i p * Λ i q) :=
  (K.integrable_and_integral_update i p q ξ hi).2.2 hξ

/-! ### Products of systems -/

/-- A finite product of sieve systems is a sieve system.

Let `K` be such a system on `C` (with s-finite volume), and for each `v` in the finite type `τ` take
a system on `ℂ` with forms `J' v`, bounds `B₀' v`, `Λ'`, `γ v`, entry map `unitOrOne`, map `ι'` back
to `ℂ` and twist `wave`. Then the products of the forms, twists and bounds make a system on
`(τ → ℂ) × C`, each form and weight being evaluated on the components of the heads in its factor:
`headAt v p = fun k ↦ (p k).1 v` at `v`, and `Prod.snd ∘ p` in `U`. -/
lemma SieveSystem.pi (K : SieveSystem u ι n J ψ B₀ Λ β) [SFinite (volume : Measure C)] {ι' : ℂˣ → ℂ}
    {Λ' : ℕ → (ℕ → ℂˣ) → ℝ} {J' : τ → ℕ → (ℕ → ℂˣ) → (ℕ → ℂˣ) → ℂ} {B₀' : τ → ℝ} {γ : τ → ℂ → ℝ}
    (h_factor : ∀ v : τ, SieveSystem unitOrOne ι' n (J' v) wave (B₀' v) Λ' (γ v)) :
    SieveSystem (Prod.map (fun x : τ → ℂ ↦ unitOrOne ∘ x) u)
      (Prod.map (fun y : τ → ℂˣ ↦ ι' ∘ y) ι) n
      (fun (i : ℕ) (p q : ℕ → (τ → ℂˣ) × U) ↦
        (∏ v : τ, J' v i (headAt v p) (headAt v q)) * J i (Prod.snd ∘ p) (Prod.snd ∘ q))
      (fun x : (τ → ℂ) × C ↦ (∏ v : τ, wave (x.1 v)) * ψ x.2)
      ((∏ v : τ, B₀' v) * B₀)
      (fun (i : ℕ) (p : ℕ → (τ → ℂˣ) × U) ↦ (∏ v : τ, Λ' i (headAt v p)) * Λ i (Prod.snd ∘ p))
      fun x : (τ → ℂ) × C ↦ (∏ v : τ, γ v (x.1 v)) * β x.2 := by
  classical
  refine
    { psi_zero := ?_
      integrable_and_integral_update := fun i p q ξ hi ↦ ?_
      posSemidef := fun {κ} _ a t ha ↦ ?_
      continuous := ?_
      norm_bot_le := fun p q ↦ ?_
      norm_le_of_isUnit_sub := fun i p q hi hξ ↦ ?_ }
  · have h_wave : wave 0 = 1 := by simp [wave]
    simp [h_wave, K.psi_zero]
  · intro f
    -- The one-variable integrands: `g v` in the factor `v`, and `h` on `C`.
    let g (v : τ) (z : ℂ) : ℂ := wave (ξ.1 v * z) *
      J' v (i + 1) (update (headAt v p) i (unitOrOne z)) (update (headAt v q) i (unitOrOne z))
    let h (c : C) : ℂ := ψ (ξ.2 * c) *
      J (i + 1) (update (Prod.snd ∘ p) i (u c)) (update (Prod.snd ∘ q) i (u c))
    have h_split : f = fun x : (τ → ℂ) × C ↦ (∏ v, g v (x.1 v)) * h x.2 := by
      funext x
      simp only [f, g, h, headAt_update, comp_update, prod_mul_distrib, Prod.map_fst, Prod.map_snd,
        Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Function.comp_apply]
      ring
    obtain ⟨h_int, h_val⟩ := integrable_and_integral_prod_mul_snd (g := g) (h := h)
      (fun v ↦ (h_factor v).integrable_mul_update hi _ _ _) (K.integrable_mul_update hi _ _ _)
    rw [h_split]
    refine ⟨h_int, fun hξ ↦ ?_, fun hξ ↦ ?_⟩
    · have h_wave : wave 0 = 1 := by simp [wave]
      have hg (v : τ) : ∫ z, g v z = J' v i (headAt v p) (headAt v q) := by
        simp only [g, hξ, Prod.fst_zero, Pi.zero_apply, zero_mul, h_wave, one_mul]
        exact (h_factor v).integral_update hi _ _
      have hh : ∫ c, h c = J i (Prod.snd ∘ p) (Prod.snd ∘ q) := by
        simp only [h, hξ, Prod.snd_zero, zero_mul, K.psi_zero, one_mul]
        exact K.integral_update hi _ _
      rw [h_val, hh]
      simp only [hg]
    · obtain ⟨hξ₁, hξ₂⟩ := Prod.isUnit_iff.1 hξ
      rw [h_val]
      refine (norm_prod_mul_le_prod_mul
        (fun v ↦ (h_factor v).norm_integral_mul_update_le hi _ _ (Pi.isUnit_iff.1 hξ₁ v))
        (K.norm_integral_mul_update_le hi _ _ hξ₂)).trans_eq ?_
      simp only [prod_mul_distrib]
      ring
  · exact posSemidef_prod_mul
      (fun v ↦ (h_factor v).posSemidef (fun k ↦ headAt v (a k)) (t.1 v)
        fun k ↦ congrArg (fun y : (τ → ℂˣ) × U ↦ y.1 v) (ha k))
      (K.posSemidef (fun k ↦ Prod.snd ∘ a k) t.2 fun k ↦ congrArg Prod.snd (ha k)) univ
  · have h_factors : Continuous fun w : (ℕ → (τ → ℂˣ) × U) × (ℕ → (τ → ℂˣ) × U) ↦
        ∏ v : τ, J' v (n + 1) (headAt v w.1) (headAt v w.2) :=
      continuous_finsetProd _ fun v _ ↦ (h_factor v).continuous.comp₂
        ((continuous_headAt v).comp continuous_fst) ((continuous_headAt v).comp continuous_snd)
    have h_snd : Continuous fun p : ℕ → (τ → ℂˣ) × U ↦ Prod.snd ∘ p :=
      continuous_pi fun k ↦ continuous_snd.comp (continuous_apply k)
    exact h_factors.mul
      (K.continuous.comp₂ (h_snd.comp continuous_fst) (h_snd.comp continuous_snd))
  · exact norm_prod_mul_le_prod_mul (fun v ↦ (h_factor v).norm_bot_le _ _) (K.norm_bot_le _ _)
  · obtain ⟨hξ₁, hξ₂⟩ := Prod.isUnit_iff.1 hξ
    refine (norm_prod_mul_le_prod_mul
      (fun v ↦ (h_factor v).norm_le_of_isUnit_sub i (headAt v p) (headAt v q) hi
        (Pi.isUnit_iff.1 hξ₁ v))
      (K.norm_le_of_isUnit_sub i (Prod.snd ∘ p) (Prod.snd ∘ q) hi hξ₂)).trans_eq ?_
    simp only [prod_mul_distrib, headAt, Prod.fst_sub, Prod.snd_sub, Prod.map_fst, Prod.map_snd,
      Pi.sub_apply, Function.comp_apply]
    ring

/-! ### Sums over all pairs from a finite family -/

/-- For `i ≤ n` and finitely many heads `a p`, the sum of `J (i + 1)` over all pairs of heads is
integrable in a common entry `u c` at position `i`. -/
lemma SieveSystem.integrable_sum_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (a : τ → ℕ → U) :
    Integrable fun c : C ↦
      ∑ p : τ, ∑ q : τ, J (i + 1) (update (a p) i (u c)) (update (a q) i (u c)) :=
  integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun _ _ ↦ K.integrable_update hi _ _

/-- The recursion summed over all pairs from finitely many heads `a p`: for `i ≤ n`, the sum of the
forms `J i` is the integral of the sum of the forms `J (i + 1)` over a common entry `u c` at
position `i`. -/
lemma SieveSystem.integral_sum_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (a : τ → ℕ → U) :
    ∫ c : C, ∑ p : τ, ∑ q : τ, J (i + 1) (update (a p) i (u c)) (update (a q) i (u c)) =
      ∑ p : τ, ∑ q : τ, J i (a p) (a q) := by
  rw [integral_finsetSum _ fun p _ ↦
    integrable_finsetSum _ fun q _ ↦ K.integrable_update hi (a p) (a q)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ K.integrable_update hi (a p) (a q)]
  exact sum_congr rfl fun q _ ↦ K.integral_update hi (a p) (a q)

/-- For `i ≤ n`, finitely many heads `a p` and a unit `ξ`, sum the forms `J (i + 1)` of the system
`K` over all pairs of heads with a common entry `u c` at position `i`. The integral of this sum
twisted by `ψ (ξ * c)` has modulus at most `β ξ * (∑ p, Λ i (a p)) ^ 2`, with `Λ` the head weights
and `β` the decay of `K`. -/
lemma SieveSystem.norm_integral_mul_sum_update_le (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ}
    (hi : i ≤ n) (a : τ → ℕ → U) {ξ : C} (hξ : IsUnit ξ) :
    ‖∫ c : C, ψ (ξ * c) *
        ∑ p : τ, ∑ q : τ, J (i + 1) (update (a p) i (u c)) (update (a q) i (u c))‖ ≤
      β ξ * (∑ p : τ, Λ i (a p)) ^ 2 := by
  have h_int (p q : τ) := K.integrable_mul_update hi (a p) (a q) ξ
  have h_bound : β ξ * (∑ p : τ, Λ i (a p)) ^ 2 =
      ∑ p : τ, ∑ q : τ, β ξ * (Λ i (a p) * Λ i (a q)) := by
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
  simp only [mul_sum univ _ (ψ _), h_bound]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ h_int p q]
  refine norm_sum_le_of_le _ fun p _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ h_int p q]
  exact norm_sum_le_of_le _ fun q _ ↦ K.norm_integral_mul_update_le hi (a p) (a q) hξ

/-- The summed recursion in one statement: for `i ≤ n`, let `F c` be the sum of the forms
`J (i + 1)` over all pairs from finitely many `heads` with entry `u c` put at position `i`. Then
`F` is integrable, its integral is the sum of the forms `J i`, and for a unit `ξ` the integral of
`ψ (ξ * c) * F c` has modulus at most `β ξ * (∑ p, Λ i (heads p)) ^ 2`, with `Λ` the head weights
and `β` the decay of the system. -/
lemma SieveSystem.integrable_and_integral_sum_update (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ}
    (hi : i ≤ n) (heads : τ → ℕ → U) :
    let F (c : C) : ℂ :=
      ∑ p : τ, ∑ q : τ, J (i + 1) (update (heads p) i (u c)) (update (heads q) i (u c))
    Integrable F ∧
    ∫ c : C, F c = ∑ p : τ, ∑ q : τ, J i (heads p) (heads q) ∧
    ∀ ξ : C, IsUnit ξ → ‖∫ c : C, ψ (ξ * c) * F c‖ ≤ β ξ * (∑ p : τ, Λ i (heads p)) ^ 2 :=
  ⟨K.integrable_sum_update hi heads, K.integral_sum_update hi heads,
    fun _ξ hξ ↦ K.norm_integral_mul_sum_update_le hi heads hξ⟩

/-! ### Positivity -/

/-- The sum of all entries of a positive semidefinite matrix is the value of its form at
`(1, …, 1)`, hence nonnegative. -/
lemma sum_entries_nonneg_of_posSemidef {κ : Type} [Fintype κ] {M : κ → κ → ℂ}
    (hM : (Matrix.of M).PosSemidef) : 0 ≤ ∑ p : κ, ∑ q : κ, M p q := by
  have h := hM.dotProduct_mulVec_nonneg (fun _ ↦ 1)
  have h_star : star (fun _ : κ ↦ (1 : ℂ)) = fun _ ↦ 1 := funext fun _ ↦ star_one ℂ
  simpa only [h_star, dotProduct, mulVec, of_apply, one_mul, mul_one] using h

/-- In a sieve system `K` with forms `J`, if finitely many heads `a p` have a common entry `t` at
position `i ≤ n`, then the sum of `J (i + 1)` over all pairs of heads is a nonnegative real
number. -/
lemma SieveSystem.sum_nonneg (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ} (hi : i ≤ n)
    (a : τ → ℕ → U) {t : U} (h_common : ∀ p : τ, a p i = t) :
    0 ≤ ∑ p : τ, ∑ q : τ, J (i + 1) (a p) (a q) := by
  -- Induction on the number `d = n - i` of integrations between the floor `i` and the top.
  suffices H : ∀ (d j : ℕ), j + d = n → ∀ (b : τ → ℕ → U) (s : U), (∀ p, b p j = s) →
      0 ≤ ∑ p, ∑ q, J (j + 1) (b p) (b q) from
    H (n - i) i (by omega) a t h_common
  intro d
  induction d with
  | zero =>
    intro j hj b s hb
    have hjn : j = n := by omega
    subst hjn
    exact sum_entries_nonneg_of_posSemidef (K.posSemidef b s hb)
  | succ d ih =>
    intro j hj b s _
    have h_next : j + 1 ≤ n := by omega
    rw [← K.integral_sum_update h_next b]
    exact integral_nonneg fun c ↦
      ih (j + 1) (by omega) (fun p ↦ update (b p) (j + 1) (u c)) (u c)
        fun p ↦ update_self (j + 1) (u c) (b p)

/-! ### Lower semicontinuity -/

/-- Fatou along sequences: an integral of nonnegative functions, each lower semicontinuous in the
parameter at `x`, is lower semicontinuous at `x`. -/
lemma lowerSemicontinuousAt_lintegral_of_aemeasurable {X P : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [MeasurableSpace P] {ρ : Measure P} {F : X → P → ℝ≥0∞} {x : X}
    (h_meas : ∀ y, AEMeasurable (F y) ρ) (h_lsc : ∀ z, LowerSemicontinuousAt (fun y ↦ F y z) x) :
    LowerSemicontinuousAt (fun y ↦ ∫⁻ z, F y z ∂ρ) x := by
  intro r hr
  by_contra h_not
  rw [not_eventually] at h_not
  obtain ⟨y, hy, h_le⟩ := exists_seq_forall_of_frequently h_not
  have h_point (z : P) : F x z ≤ liminf (fun m ↦ F (y m) z) atTop :=
    (lowerSemicontinuousAt_iff_le_liminf.1 (h_lsc z)).trans
      (hy.liminf_le_liminf_comp (u := fun w ↦ F w z))
  have h_chain : ∫⁻ z, F x z ∂ρ ≤ r :=
    calc ∫⁻ z, F x z ∂ρ ≤ ∫⁻ z, liminf (fun m ↦ F (y m) z) atTop ∂ρ := lintegral_mono h_point
      _ ≤ liminf (fun m ↦ ∫⁻ z, F (y m) z ∂ρ) atTop := lintegral_liminf_le' fun m ↦ h_meas (y m)
      _ ≤ r := liminf_le_of_frequently_le' (Frequently.of_forall fun m ↦ not_lt.1 (h_le m))
  exact absurd hr (not_lt.2 h_chain)

variable [TopologicalSpace C] [FirstCountableTopology C]

/-- In a sieve system `K` with forms `J`, let finitely many heads `b y p`, depending on `y : C`,
have a common entry `c y` at position `i ≤ n` for each `y`. The sum of `J (i + 1)` over all pairs
of heads, which is a nonnegative real number, is lower semicontinuous in `y` at each point `x` where
the heads are continuous. This is stated for `ENNReal.ofReal` of its real part. -/
lemma SieveSystem.lowerSemicontinuousAt_sum (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ}
    (hi : i ≤ n) (b : C → τ → ℕ → U) {c : C → U} (h_common : ∀ (y : C) (p : τ), b y p i = c y)
    {x : C} (h_cont : ∀ p : τ, ContinuousAt (fun y : C ↦ b y p) x) :
    LowerSemicontinuousAt
      (fun y : C ↦ ENNReal.ofReal (RCLike.re (∑ p : τ, ∑ q : τ, J (i + 1) (b y p) (b y q)))) x := by
  suffices H : ∀ (d j : ℕ), j + d = n → ∀ (e : C → τ → ℕ → U) (s : C → U),
      (∀ y p, e y p j = s y) → (∀ p, ContinuousAt (fun y : C ↦ e y p) x) →
      LowerSemicontinuousAt
        (fun y : C ↦ ENNReal.ofReal (RCLike.re (∑ p, ∑ q, J (j + 1) (e y p) (e y q)))) x from
    H (n - i) i (by omega) b c h_common h_cont
  intro d
  induction d with
  | zero =>
    -- The top form is continuous.
    intro j hj e s _ he
    have hJ : Continuous (J (j + 1)).uncurry := by
      have hjn : j = n := by omega
      rw [hjn]
      exact K.continuous
    have h_term (p q : τ) : ContinuousAt (fun y ↦ J (j + 1) (e y p) (e y q)) x :=
      hJ.continuousAt.comp (f := fun y ↦ (e y p, e y q)) ((he p).prodMk (he q))
    have h_sum : ContinuousAt (fun y ↦ ∑ p, ∑ q, J (j + 1) (e y p) (e y q)) x :=
      tendsto_finsetSum _ fun p _ ↦ tendsto_finsetSum _ fun q _ ↦ h_term p q
    exact (ENNReal.continuous_ofReal.continuousAt.comp
      (RCLike.continuous_re.continuousAt.comp h_sum)).lowerSemicontinuousAt
  | succ d ih =>
    intro j hj e s _ he
    have h_next : j + 1 ≤ n := by omega
    -- `G y z` is the sum one floor up, at the heads `e y p` extended by the entry `u z`.
    let G (y z : C) : ℂ :=
      ∑ p, ∑ q, J (j + 1 + 1) (update (e y p) (j + 1) (u z)) (update (e y q) (j + 1) (u z))
    have h_int (y : C) : Integrable (G y) := K.integrable_sum_update h_next (e y)
    have h_re_nonneg (y z : C) : 0 ≤ RCLike.re (G y z) :=
      (RCLike.nonneg_iff.1 (K.sum_nonneg h_next _ fun p ↦ update_self (j + 1) (u z) (e y p))).1
    have h_eq : (fun y ↦ ENNReal.ofReal (RCLike.re (∑ p, ∑ q, J (j + 1) (e y p) (e y q)))) =
        fun y ↦ ∫⁻ z, ENNReal.ofReal (RCLike.re (G y z)) := by
      funext y
      rw [← K.integral_sum_update h_next (e y), ← integral_re (h_int y)]
      exact ofReal_integral_eq_lintegral_ofReal (h_int y).re (.of_forall (h_re_nonneg y))
    rw [h_eq]
    refine lowerSemicontinuousAt_lintegral_of_aemeasurable
      (fun y ↦ (h_int y).re.aemeasurable.ennreal_ofReal) fun z ↦ ?_
    exact ih (j + 1) (by omega) (fun y p ↦ update (e y p) (j + 1) (u z)) (fun _ ↦ u z)
      (fun y p ↦ update_self (j + 1) (u z) (e y p))
      fun p ↦ (he p).update (j + 1) continuousAt_const

/-- In a sieve system `K` with forms `J`, let finitely many sequences `heads x p` have a common
entry `entry x` at position `i ≤ n` for each `x`. Then the sum `F x` of `J (i + 1)` over all pairs
of heads is a nonnegative real number, and `ENNReal.ofReal` of its real part is lower semicontinuous
at each `x` where the heads are continuous. -/
lemma SieveSystem.sum_nonneg_and_lowerSemicontinuousAt (K : SieveSystem u ι n J ψ B₀ Λ β) {i : ℕ}
    (hi : i ≤ n) (heads : C → τ → ℕ → U) {entry : C → U}
    (h_common : ∀ (x : C) (p : τ), heads x p i = entry x) :
    let F (x : C) : ℂ := ∑ p : τ, ∑ q : τ, J (i + 1) (heads x p) (heads x q)
    (∀ x : C, 0 ≤ F x) ∧
    ∀ x : C,
      (∀ p : τ, ContinuousAt (fun y : C ↦ heads y p) x) →
      LowerSemicontinuousAt (fun y : C ↦ ENNReal.ofReal (RCLike.re (F y))) x :=
  ⟨fun x ↦ K.sum_nonneg hi (heads x) (h_common x),
    fun _x h_cont ↦ K.lowerSemicontinuousAt_sum hi heads h_common h_cont⟩

end New

end
