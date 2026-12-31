import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# Heights: size at infinity against divisibility at the primes

Model: a prime `l` together with an `l`-adic absolute value `x ↦ ‖ι x‖` on `ℂ`.  A family `y ι` has
height at most `c` if one common multiplier `H ≠ 0` has `log ‖σ H‖ ≤ α` for every conjugate,
`log ‖ι (H y ι)‖ ≤ h l` at the prime of `ι`, and `α + ∑ h l ≤ c` over every finite set of primes.
All bounds are natural logarithms (the weight `log l` is absorbed in `h l`, which may have any
sign).  The product formula is unique factorisation, and it is applied to the constant term of the
minimal polynomial of `H`, which is `±` the product of its conjugates.
-/

open Real Finset Polynomial IntermediateField Padic PadicAlgCl

namespace New

/-- A prime `l` together with an isomorphism `ℂ ≃+* ℚ̄_l`, i.e. an `l`-adic absolute value on `ℂ`. -/
structure PrimePadicIso : Type where
  prime : Nat.Primes
  iso : ℂ ≃+* PadicAlgCl prime

variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

/-- Height at most `c`: the sum of the logarithmic sizes of `H y` at all places. -/
def HeightLe (c : ℝ) (y : PrimePadicIso → ℂ) : Prop :=
  ∃ (H : ℂ) (α : ℝ) (h : ℕ → ℝ), H ≠ 0 ∧
    (∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α) ∧
    (∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (h ι.prime)) ∧
    ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, h l ≤ c

/-- `log n = ∑_{p < M} v_p(n) log p` for `0 < n < M`. -/
lemma log_natCast_eq_sum_primes_lt {n M : ℕ} (hn : n ≠ 0) (hnM : n < M) :
    log n = ∑ p ∈ range M with p.Prime, (padicValNat p n : ℝ) * log p := by
  have hsub : n.factorization.support ⊆ {p ∈ range M | p.Prime} := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact mem_filter.2 ⟨mem_range.2 ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp.2.1).trans_lt hnM),
      hp.1⟩
  rw [log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsub _ (by simp)]
  exact sum_congr rfl fun p hp ↦ by rw [Nat.factorization_def n (mem_filter.1 hp).2]

/-- **Product formula** for `q ∈ ℚ`: `log |q| + ∑_p log |q|_p = 0`. -/
lemma log_product_formula {M : ℕ} {q : ℚ} (h_num_lt : q.num.natAbs < M) (h_den_lt : q.den < M) :
    log q + ∑ p ∈ range M with p.Prime, log (padicNorm p q) = 0 := by
  obtain rfl | hq := eq_or_ne q 0
  · simp
  have hnum : q.num.natAbs ≠ 0 := by simpa using hq
  have log_q : log q = log q.num.natAbs - log q.den := by simp [q.cast_def, log_div, hq]
  have log_norm (p : ℕ) : log (padicNorm p q)
      = (padicValNat p q.den : ℝ) * log p - (padicValNat p q.num.natAbs : ℝ) * log p := by
    simp [padicNorm.eq_zpow_of_nonzero hq, padicValRat, padicValInt, sub_mul]
  rw [log_q, log_natCast_eq_sum_primes_lt hnum h_num_lt,
    log_natCast_eq_sum_primes_lt q.den_nz h_den_lt, sum_congr rfl fun p _ ↦ log_norm p,
    sum_sub_distrib]
  ring

/-- A product of `m` numbers of size at most `eᵇ` has size at most `e^{mb}`. -/
lemma norm_multiset_prod_le_exp {F : Type*} [NormedField F] {b : ℝ} (s : Multiset F)
    (hs : ∀ r ∈ s, ‖r‖ ≤ exp b) : ‖s.prod‖ ≤ exp (s.card * b) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, Nat.cast_succ, add_one_mul, add_comm,
      exp_add]
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)) (norm_nonneg _) (exp_nonneg _)

/-- Liouville bound: the constant term of the minimal polynomial of `H` is `±` the product of the
conjugates of `H`, so its size in `F` is at most `e^{n b}`. -/
lemma norm_coeff_zero_minpoly_le {F : Type} [NormedField F] [CharZero F] [IsAlgClosed F]
    (hF : Cardinal.mk ℂ = Cardinal.mk F) {H : ℂ} (h_alg : IsAlgebraic ℚ H) {b : ℝ}
    (hb : ∀ ι : ℂ ≃+* F, ‖ι H‖ ≤ exp b) :
    ‖algebraMap ℚ F ((minpoly ℚ H).coeff 0)‖ ≤ exp ((minpoly ℚ H).natDegree * b) := by
  have hint : IsIntegral ℚ H := h_alg.isIntegral
  have : FiniteDimensional ℚ ℚ⟮H⟯ := adjoin.finiteDimensional hint
  have : Countable ℚ⟮H⟯ := (Module.finBasis ℚ ℚ⟮H⟯).equivFun.injective.countable
  set g : F[X] := (minpoly ℚ H).map (algebraMap ℚ F) with hg
  have hmonic : g.Monic := (minpoly.monic hint).map _
  have hsplits : g.Splits := IsAlgClosed.splits g
  have hcard : g.roots.card = (minpoly ℚ H).natDegree := by
    rw [← hsplits.natDegree_eq_card_roots, hg, natDegree_map]
  have hroot : ∀ r ∈ g.roots, ‖r‖ ≤ exp b := by
    intro r hr
    let σ : ℚ⟮H⟯ →ₐ[ℚ] F := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨r, hr⟩
    obtain ⟨ι, hι⟩ : ∃ ι : ℂ ≃+* F, ∀ a : ℚ⟮H⟯, ι (ℚ⟮H⟯.val.toRingHom a) = σ.toRingHom a :=
      New.exists_ringEquiv_extend hF _ _ Subtype.val_injective σ.toRingHom.injective
    have h : ι H = r := by
      simpa [σ, algHomAdjoinIntegralEquiv_symm_apply_gen] using hι (AdjoinSimple.gen ℚ H)
    exact h ▸ hb ι
  have h0 : g.coeff 0 = (-1) ^ g.natDegree * g.roots.prod := by
    rw [hsplits.coeff_zero_eq_leadingCoeff_mul_prod_roots, hmonic.leadingCoeff, mul_one]
  rw [← coeff_map, ← hg, h0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← hcard]
  exact norm_multiset_prod_le_exp _ hroot

namespace HeightLe

/-! ### The calculus of heights -/

lemma mono (hy : HeightLe c y) (hc : c ≤ c')
    (h_le : ∀ ι : PrimePadicIso, ‖ι.iso (y' ι)‖ ≤ ‖ι.iso (y ι)‖) : HeightLe c' y' := by
  obtain ⟨H, α, h, hH, hα, hy, hsum⟩ := hy
  refine ⟨H, α, h, hH, hα, fun ι ↦ le_trans ?_ (hy ι), fun T hT ↦ (hsum T hT).trans hc⟩
  simp only [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (h_le ι) (norm_nonneg _)

/-- A rational power of an integer prime to `l` is an `l`-adic unit. -/
lemma rpow_mul (hy : HeightLe c y) (hc : c ≤ c') {N : PrimePadicIso → ℕ}
    (hN : ∀ ι : PrimePadicIso, Nat.Coprime ι.prime (N ι)) (e : PrimePadicIso → ℚ) :
    HeightLe c' fun ι : PrimePadicIso ↦ ((N ι : ℝ) ^ (e ι : ℝ) : ℝ) * y ι := by
  refine hy.mono hc fun ι ↦ ?_
  have h_exp : (e ι : ℝ) * (e ι).den = (e ι).num := mod_cast (e ι).mul_den_eq_num
  have h_pow : (((N ι : ℝ) ^ (e ι : ℝ) : ℝ) : ℂ) ^ (e ι).den = (N ι : ℂ) ^ (e ι).num := by
    simp [← Complex.ofReal_pow, ← rpow_mul_natCast, h_exp]
  have h_unit : ‖ι.iso ((N ι : ℝ) ^ (e ι : ℝ) : ℝ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (e ι).den_nz, ← norm_pow, ← map_pow, h_pow]
    simp [(hN ι).norm_natCast_eq_one]
  rw [map_mul, norm_mul, h_unit, one_mul]

lemma of_mul_le {H : ℂ} {α : ℝ} {e : ℕ → ℝ} (hH : H ≠ 0) (hα : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp α)
    (he : ∀ ι : PrimePadicIso, ‖ι.iso (H * y ι)‖ ≤ exp (e ι.prime))
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → α + ∑ l ∈ T, e l ≤ c) : HeightLe c y :=
  ⟨H, α, e, hH, hα, he, h_sum⟩

lemma of_le {e : ℕ → ℝ} (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e ι.prime)) : HeightLe c y :=
  of_mul_le (α := 0) one_ne_zero (by simp) (by simpa using h_norm) (by simpa using h_sum)

lemma inv_const {H : ℂ} (hH : H ≠ 0) (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ H‖ ≤ exp c) :
    HeightLe c fun _ : PrimePadicIso ↦ H⁻¹ :=
  of_mul_le (e := 0) hH h_conj (by simp [hH]) (by simp)

/-- Logarithms add: heights of products add. -/
lemma mul (hy : HeightLe c y) (hy' : HeightLe c' y') : HeightLe (c + c') (y * y') := by
  obtain ⟨H, α, h, hH, hα, hy, hsum⟩ := hy
  obtain ⟨H', α', h', hH', hα', hy', hsum'⟩ := hy'
  refine ⟨H * H', α + α', fun l ↦ h l + h' l, mul_ne_zero hH hH', fun σ ↦ ?_, fun ι ↦ ?_,
    fun T hT ↦ ?_⟩
  · rw [map_mul, norm_mul, exp_add]
    exact mul_le_mul (hα σ) (hα' σ) (norm_nonneg _) (exp_nonneg _)
  · rw [Pi.mul_apply, mul_mul_mul_comm, map_mul, norm_mul, exp_add]
    exact mul_le_mul (hy ι) (hy' ι) (norm_nonneg _) (exp_nonneg _)
  · rw [sum_add_distrib]
    linarith [hsum T hT, hsum' T hT]

lemma prod {κ : Type*} {s : Finset κ} {c : κ → ℝ} {y : κ → PrimePadicIso → ℂ}
    (hy : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s, c i) (∏ i ∈ s, y i) := by
  induction s using cons_induction with
  | empty => exact of_le (e := 0) (by simp) (by simp)
  | cons i s hi ih =>
    rw [sum_cons, prod_cons]
    exact (hy i (mem_cons_self i s)).mul (ih fun j hj ↦ hy j (mem_cons_of_mem hj))

lemma pow (hy : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by
  simpa using prod (s := range n) (c := fun _ ↦ c) (y := fun _ ↦ y) fun _ _ ↦ hy

/-- The constant family `1` has nonnegative height: product formula for the constant term `q` of
the minimal polynomial of the multiplier, `0 = log |q| + ∑ log |q|_p ≤ n (α + ∑ h_p)`. -/
lemma nonneg_of_one (h_one : HeightLe c 1) : 0 ≤ c := by
  obtain ⟨H, α, h, hH, hα, hy, hsum⟩ := h_one
  have h_padic (l : ℕ) [hl : Fact l.Prime] (ι : ℂ ≃+* PadicAlgCl l) : ‖ι H‖ ≤ exp (h l) := by
    simpa using hy ⟨⟨l, hl.out⟩, ι⟩
  have h_alg : IsAlgebraic ℚ H :=
    New.isAlgebraic_of_norm_complexToCp_le (ℓ := 2) (c := exp (h 2))
      fun ι ↦ by simpa using h_padic 2 ι
  have hint : IsIntegral ℚ H := h_alg.isIntegral
  set q : ℚ := (minpoly ℚ H).coeff 0 with hq_def
  set n : ℕ := (minpoly ℚ H).natDegree with hn_def
  have hq : q ≠ 0 := minpoly.coeff_zero_ne_zero hint hH
  have hn : 0 < n := minpoly.natDegree_pos hint
  have h_inf : log q ≤ n * α := by
    rw [← log_abs, log_le_iff_le_exp (by simpa using hq)]
    simpa using norm_coeff_zero_minpoly_le (F := ℂ) rfl h_alg hα
  have h_fin (l : ℕ) (hl : l.Prime) : log (padicNorm l q) ≤ n * h l := by
    have : Fact l.Prime := ⟨hl⟩
    rw [← Padic.eq_padicNorm, log_le_iff_le_exp (norm_pos_iff.2 (Rat.cast_ne_zero.2 hq)),
      ← PadicAlgCl.norm_extends]
    simpa using norm_coeff_zero_minpoly_le New.mk_complex_eq_mk_padicAlgCl h_alg (h_padic l)
  let N : ℕ := q.num.natAbs + q.den + 1
  refine nonneg_of_mul_nonneg_right ?_ (Nat.cast_pos.2 hn)
  calc 0 = log q + ∑ l ∈ range N with l.Prime, log (padicNorm l q) :=
      (log_product_formula (by omega) (by omega)).symm
    _ ≤ n * α + ∑ l ∈ range N with l.Prime, n * h l :=
      add_le_add h_inf (sum_le_sum fun l hl ↦ h_fin l (mem_filter.1 hl).2)
    _ = n * (α + ∑ l ∈ range N with l.Prime, h l) := by rw [mul_add, mul_sum]
    _ ≤ n * c := mul_le_mul_of_nonneg_left (hsum _ fun l hl ↦ (mem_filter.1 hl).2) n.cast_nonneg

/-- Liouville's inequality: a nonzero number of height `≤ c` cannot have all its conjugates smaller
than `e^{-c}`. -/
lemma neg_le_of_norm_map_le {z : ℂ} (h_height : HeightLe c fun _ : PrimePadicIso ↦ z) (hz : z ≠ 0)
    (h_conj : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ exp c') : -c ≤ c' := by
  have h_one : HeightLe (c' + c) 1 := by
    have h := (inv_const hz h_conj).mul h_height
    have e : ((fun _ : PrimePadicIso ↦ z⁻¹) * fun _ ↦ z) = 1 := by
      funext ι; simp [hz]
    rwa [e] at h
  linarith [h_one.nonneg_of_one]

end HeightLe

end New
