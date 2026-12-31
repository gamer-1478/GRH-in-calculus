import Lib.General.Algebra.AdicCompletion

/-!
# Series `∑ z^{p^i}`, congruences and convergent sums

Model: coefficient vectors. Up to any degree a series `∑_{i∈I} z^{p^i}` is a finite sum, so
identities are finite computations modulo `z^M`; `π ∣ F` is a condition on every coefficient.
-/

section PrimePowerSeries

open PowerSeries Finset

namespace New
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] {I J : Set ℕ}

variable (R p I) in
open Classical in
/-- Coefficient `1` at the degrees `p^i`, `i ∈ I`. -/
noncomputable def primePowerSeries : R⟦X⟧ :=
  mk fun n : ℕ ↦ if ∃ i ∈ I, n = p ^ i then 1 else 0

omit [Fact p.Prime] in
lemma map_primePowerSeries {S : Type*} [CommRing S] (f : R →+* S) :
    (primePowerSeries R p I).map f = primePowerSeries S p I := by
  ext n
  simp only [primePowerSeries, coeff_map, coeff_mk, apply_ite f, map_one, map_zero]

/-- Modulo `z^M` the series is the finite sum of its terms with `i < M`. -/
lemma X_pow_dvd_primePowerSeries_sub (I : Set ℕ) (M : ℕ) [DecidablePred (· ∈ I)] :
    (X : R⟦X⟧) ^ M ∣ primePowerSeries R p I - ∑ i ∈ (range M).filter (· ∈ I), X ^ p ^ i := by
  classical
  have h_inj : Function.Injective fun i : ℕ ↦ p ^ i :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le
  refine X_pow_dvd_iff.2 fun n hn ↦ ?_
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [primePowerSeries, coeff_mk, coeff_X_pow]
  split_ifs with h
  · obtain ⟨i, hi, rfl⟩ := h
    have hiM : i < M := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).trans hn
    rw [sum_eq_single i (fun j _ hj ↦ if_neg fun e ↦ hj (h_inj e).symm)
      (fun h ↦ absurd (mem_filter.2 ⟨mem_range.2 hiM, hi⟩) h), if_pos rfl]
  · exact (sum_eq_zero fun i hi ↦ if_neg fun e ↦ h ⟨i, (mem_filter.1 hi).2, e⟩).symm

/-- Frobenius is additive, so it shifts every exponent `p^i` of the finite sum to `p^{i+1}`. -/
lemma primePowerSeries_even_pow [CharP R p] :
    primePowerSeries R p {i : ℕ | Even i} ^ p = primePowerSeries R p {i : ℕ | Odd i} := by
  classical
  nontriviality R
  have : CharP R⟦X⟧ p := charP_of_injective_ringHom (C_injective (R := R)) p
  refine PowerSeries.ext fun n ↦ ?_
  set S : R⟦X⟧ := ∑ i ∈ (range (n + 1)).filter (· ∈ {i : ℕ | Even i}), X ^ p ^ i with hS
  have h1 : (X : R⟦X⟧) ^ (n + 1) ∣ primePowerSeries R p {i : ℕ | Even i} ^ p - S ^ p :=
    (X_pow_dvd_primePowerSeries_sub _ _).trans (sub_dvd_pow_sub_pow _ _ _)
  have h2 : coeff n (S ^ p) = coeff n (primePowerSeries R p {i : ℕ | Odd i}) := by
    rw [hS, sum_pow_char p, map_sum]
    have h_inj : Function.Injective fun i : ℕ ↦ p ^ i :=
      Nat.pow_right_injective (Fact.out : p.Prime).two_le
    simp only [← pow_mul, ← pow_succ, coeff_X_pow, primePowerSeries, coeff_mk, Set.mem_ofPred_eq]
    split_ifs with h
    · obtain ⟨i, ⟨k, rfl⟩, rfl⟩ := h
      have hk : 2 * k < p ^ (2 * k + 1) :=
        (Nat.lt_succ_self _).trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
      rw [sum_eq_single (2 * k) (fun j _ hj ↦ if_neg fun e ↦ hj (by
          have := h_inj e; omega)) (fun h ↦ absurd (mem_filter.2
          ⟨mem_range.2 (by omega), even_two_mul k⟩) h), if_pos rfl]
    · refine sum_eq_zero fun i hi ↦ if_neg fun e ↦ h ⟨i + 1, ?_, e⟩
      exact (mem_filter.1 hi).2.add_one
  rw [← h2, ← sub_eq_zero, ← map_sub]
  exact X_pow_dvd_iff.1 h1 n (Nat.lt_succ_self n)

omit [Fact p.Prime] in
lemma exists_eq_pow_add_pow_of_coeff_mul_ne_zero {n : ℕ}
    (h_coeff : coeff n (primePowerSeries R p I * primePowerSeries R p J) ≠ 0) :
    ∃ i ∈ I, ∃ j ∈ J, n = p ^ i + p ^ j := by
  have supp {K : Set ℕ} {a : ℕ} (ha : coeff a (primePowerSeries R p K) ≠ 0) :
      ∃ i ∈ K, a = p ^ i := by
    by_contra h
    exact ha (by simp [primePowerSeries, h])
  rw [coeff_mul] at h_coeff
  obtain ⟨⟨a, b⟩, hab, hne⟩ := exists_ne_zero_of_sum_ne_zero h_coeff
  obtain ⟨i, hi, rfl⟩ := supp (left_ne_zero_of_mul hne)
  obtain ⟨j, hj, rfl⟩ := supp (right_ne_zero_of_mul hne)
  exact ⟨i, hi, j, hj, (mem_antidiagonal.1 hab).symm⟩

/-- The smaller exponent is `j`, the difference is `e`. -/
lemma exists_pow_add_pow_eq (p i i' : ℕ) :
    ∃ e j : ℕ, (Odd e ↔ Odd (i + i')) ∧ p ^ i + p ^ i' = (p ^ e + 1) * p ^ j := by
  refine ⟨max i i' - min i i', min i i', by simp only [Nat.odd_iff]; omega, ?_⟩
  rw [add_mul, one_mul, ← pow_add, Nat.sub_add_cancel min_le_max]
  rcases le_total i i' with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

/-- If `j < j'` then, cancelling `p^j`, the number `p^e + 1` would be divisible by `p`. -/
lemma injective_pow_add_one_mul_pow (hp : p ≠ 2) :
    Function.Injective fun x : ℕ × ℕ ↦ (p ^ x.1 + 1) * p ^ x.2 := by
  have hpr : p.Prime := Fact.out
  have nd (e : ℕ) : ¬p ∣ p ^ e + 1 := by
    intro h
    rcases e.eq_zero_or_pos with rfl | he
    · exact hp ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1 (by simpa using h))
    · exact hpr.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p he.ne')).1 h)
  have le (e j e' j' : ℕ) (h : (p ^ e + 1) * p ^ j = (p ^ e' + 1) * p ^ j') : j' ≤ j := by
    by_contra hlt
    obtain ⟨k, rfl⟩ : ∃ k, j' = j + (k + 1) := ⟨j' - j - 1, by omega⟩
    have : p ^ e + 1 = (p ^ e' + 1) * p ^ (k + 1) :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hpr.pos j) (by rw [h, pow_add]; ring)
    exact nd e (this ▸ dvd_mul_of_dvd_right (dvd_pow_self p k.succ_ne_zero) _)
  rintro ⟨e, j⟩ ⟨e', j'⟩ h
  obtain rfl : j = j' := le_antisymm (le _ _ _ _ h.symm) (le _ _ _ _ h)
  have h' : p ^ e = p ^ e' := Nat.succ_injective (Nat.eq_of_mul_eq_mul_right (pow_pos hpr.pos j) h)
  rw [Nat.pow_right_injective hpr.two_le h']

lemma pow_add_pow_eq_iff (hp : p ≠ 2) {i i' e j : ℕ} :
    p ^ i + p ^ i' = (p ^ e + 1) * p ^ j ↔ (i, i') = (e + j, j) ∨ (i, i') = (j, e + j) := by
  constructor
  · intro h
    obtain ⟨e₀, j₀, -, h₀⟩ := exists_pow_add_pow_eq p i i'
    have hmin : min i i' = j ∧ max i i' - min i i' = e := by
      have h1 : p ^ i + p ^ i' = (p ^ (max i i' - min i i') + 1) * p ^ min i i' := by
        rw [add_mul, one_mul, ← pow_add, Nat.sub_add_cancel min_le_max]
        rcases le_total i i' with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, add_comm]
        · rw [max_eq_left hle, min_eq_right hle]
      have h2 := injective_pow_add_one_mul_pow hp
        (a₁ := (max i i' - min i i', min i i')) (a₂ := (e, j)) (h1.symm.trans h)
      exact ⟨congrArg Prod.snd h2, congrArg Prod.fst h2⟩
    simp only [Prod.mk.injEq]
    omega
  · simp only [Prod.mk.injEq]
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rw [pow_add] <;> ring

open scoped Classical in
/-- The Cauchy product has exactly the two candidate pairs. -/
lemma coeff_primePowerSeries_mul (hp : p ≠ 2) (e j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j) (primePowerSeries R p I * primePowerSeries R p J) =
      ∑ x ∈ ({(e + j, j), (j, e + j)} : Finset (ℕ × ℕ)), if x.1 ∈ I ∧ x.2 ∈ J then 1 else 0 := by
  set n := (p ^ e + 1) * p ^ j with hn
  set M := max (n + 1) (e + j + 1) with hM
  -- replace both series by their finite sums
  have trunc (K : Set ℕ) : (X : R⟦X⟧) ^ (n + 1) ∣
      primePowerSeries R p K - ∑ i ∈ (range M).filter (· ∈ K), X ^ p ^ i :=
    (pow_dvd_pow X (le_max_left _ _)).trans (X_pow_dvd_primePowerSeries_sub K M)
  set F := ∑ i ∈ (range M).filter (· ∈ I), (X : R⟦X⟧) ^ p ^ i with hF
  set G := ∑ i ∈ (range M).filter (· ∈ J), (X : R⟦X⟧) ^ p ^ i with hG
  have hdvd : (X : R⟦X⟧) ^ (n + 1) ∣ primePowerSeries R p I * primePowerSeries R p J - F * G := by
    have e' : primePowerSeries R p I * primePowerSeries R p J - F * G =
        (primePowerSeries R p I - F) * primePowerSeries R p J
          + F * (primePowerSeries R p J - G) := by ring
    rw [e']
    exact dvd_add (dvd_mul_of_dvd_left (trunc I) _) (dvd_mul_of_dvd_right (trunc J) _)
  have h0 := X_pow_dvd_iff.1 hdvd n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h0
  have hsum : coeff n (F * G) = ∑ x ∈ (range M).filter (· ∈ I) ×ˢ (range M).filter (· ∈ J),
      if x ∈ ({(e + j, j), (j, e + j)} : Finset (ℕ × ℕ)) then 1 else 0 := by
    rw [hF, hG, sum_mul_sum, ← sum_product', map_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← pow_add, coeff_X_pow]
    refine if_congr ?_ rfl rfl
    rw [mem_insert, mem_singleton, ← pow_add_pow_eq_iff (p := p) hp, ← hn, eq_comm]
  rw [h0, hsum, sum_ite_mem, sum_ite, sum_const_zero, add_zero]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext ⟨a, b⟩
  simp only [mem_inter, mem_product, mem_filter, mem_range]
  constructor
  · rintro ⟨⟨⟨-, ha⟩, -, hb⟩, h⟩
    exact ⟨h, ha, hb⟩
  · rintro ⟨h, ha, hb⟩
    have : a < M ∧ b < M := by
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
      omega
    exact ⟨⟨⟨this.1, ha⟩, this.2, hb⟩, h⟩

lemma coeff_primePowerSeries_odd_mul_even (hp : p ≠ 2) {e : ℕ} (he : Odd e) (j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j)
      (primePowerSeries R p {i : ℕ | Odd i} * primePowerSeries R p {i : ℕ | Even i}) = 1 := by
  have h_ne : (e + j, j) ≠ (j, e + j) := by
    intro h; have := (Prod.mk.inj h).2; have := he.pos; omega
  rw [coeff_primePowerSeries_mul hp, sum_pair h_ne]
  rcases j.even_or_odd with hj | hj
  · simp [hj, he.add_even hj, Nat.not_odd_iff_even.2 hj]
  · simp [hj, he.add_odd hj, Nat.not_even_iff_odd.2 hj]

lemma coeff_primePowerSeries_univ_sq (hp : p ≠ 2) (e j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j) (primePowerSeries R p Set.univ ^ 2) = if e = 0 then 1 else 2 := by
  rw [sq, coeff_primePowerSeries_mul hp]
  split_ifs with he
  · simp [he]
  · rw [sum_pair (fun h ↦ by have := (Prod.mk.inj h).2; omega)]
    simp [one_add_one_eq_two]

section Sums
open WithPiTopology
variable [TopologicalSpace R]

/-- Coefficient by coefficient: in degree `n` at most one term of the family is nonzero. -/
lemma hasSum_smul_X_pow_mul_X_pow (hp : p ≠ 2) {S : Set ℕ} {l : ℕ → ℕ → R} {f : R⟦X⟧}
    (h_coeff : ∀ e ∈ S, ∀ j : ℕ, coeff ((p ^ e + 1) * p ^ j) f = l e j)
    (h_support : ∀ n : ℕ, coeff n f ≠ 0 → ∃ e ∈ S, ∃ j : ℕ, n = (p ^ e + 1) * p ^ j) :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2) f := by
  have h_inj : Function.Injective fun x : S × ℕ ↦ (p ^ (x.1 : ℕ) + 1) * p ^ x.2 :=
    (injective_pow_add_one_mul_pow hp).comp (Subtype.val_injective.prodMap Function.injective_id)
  have h_term (x : S × ℕ) (n : ℕ) :
      coeff n (l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2) =
        if n = (p ^ (x.1 : ℕ) + 1) * p ^ x.2 then l x.1 x.2 else 0 := by
    rw [coeff_smul, ← pow_succ, ← pow_mul, coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine (hasSum_iff_hasSum_coeff R).2 fun d ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n, d = Finsupp.single () n := ⟨d (), Finsupp.unique_single d⟩
  change HasSum (fun x : S × ℕ ↦
    coeff n (l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2)) (coeff n f)
  simp only [h_term]
  by_cases h : ∃ x : S × ℕ, n = (p ^ (x.1 : ℕ) + 1) * p ^ x.2
  · obtain ⟨x, rfl⟩ := h
    rw [h_coeff _ x.1.2]
    have := hasSum_single (f := fun y : S × ℕ ↦
        if (p ^ (x.1 : ℕ) + 1) * p ^ x.2 = (p ^ (y.1 : ℕ) + 1) * p ^ y.2 then l y.1 y.2 else 0)
      x fun y hy ↦ if_neg fun e ↦ hy (h_inj e).symm
    simpa using this
  · have h0 : coeff n f = 0 := by
      by_contra hn
      obtain ⟨e, he, j, rfl⟩ := h_support n hn
      exact h ⟨(⟨e, he⟩, j), rfl⟩
    simp only [h0, if_neg fun e ↦ h ⟨_, e⟩]
    exact hasSum_zero

lemma hasSum_primePowerSeries_odd_mul_even (hp : p ≠ 2) (l : R) :
    HasSum (fun x : {e : ℕ | Odd e} × ℕ ↦ l • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2)
      (l • (primePowerSeries R p {i : ℕ | Odd i} * primePowerSeries R p {i : ℕ | Even i})) := by
  refine hasSum_smul_X_pow_mul_X_pow hp (l := fun _ _ ↦ l) (fun e he j ↦ ?_) fun n hn ↦ ?_
  · simp [coeff_primePowerSeries_odd_mul_even hp he]
  · rw [coeff_smul] at hn
    obtain ⟨i, hi, i', hi', rfl⟩ :=
      exists_eq_pow_add_pow_of_coeff_mul_ne_zero (right_ne_zero_of_smul hn)
    obtain ⟨e, j, he, h_eq⟩ := exists_pow_add_pow_eq p i i'
    exact ⟨e, he.2 (Odd.add_even hi hi'), j, h_eq⟩

lemma hasSum_primePowerSeries_univ_sq_sub (hp : p ≠ 2) {half : R} (h_half : 2 * half = 1) (l : R) :
    HasSum (fun x : ↥(Set.univ : Set ℕ) × ℕ ↦
        (if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l) •
          (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2)
      (l • (primePowerSeries R p Set.univ ^ 2 - half • X ^ 2)) := by
  have two (e j : ℕ) : (p ^ e + 1) * p ^ j = 2 ↔ e = 0 ∧ j = 0 := by
    have h := (injective_pow_add_one_mul_pow hp).eq_iff (a := (e, j)) (b := (0, 0))
    simpa [Prod.ext_iff] using h
  refine hasSum_smul_X_pow_mul_X_pow hp
    (l := fun e j ↦ if e = 0 then if j = 0 then l * half else l else 2 * l)
    (fun e _ j ↦ ?_) fun n hn ↦ ?_
  · rw [coeff_smul, map_sub, coeff_primePowerSeries_univ_sq hp, coeff_smul, coeff_X_pow,
      smul_eq_mul, smul_eq_mul]
    by_cases he : e = 0
    · by_cases hj : j = 0
      · rw [if_pos ((two e j).2 ⟨he, hj⟩), if_pos he, if_pos he, if_pos hj]
        linear_combination (-l) * h_half
      · rw [if_neg fun h ↦ hj ((two e j).1 h).2, if_pos he, if_pos he, if_neg hj]
        ring
    · rw [if_neg fun h ↦ he ((two e j).1 h).1, if_neg he, if_neg he]
      ring
  · by_cases h2 : n = 2
    · exact ⟨0, Set.mem_univ 0, 0, h2.trans ((two 0 0).2 ⟨rfl, rfl⟩).symm⟩
    have h : coeff n (primePowerSeries R p Set.univ * primePowerSeries R p Set.univ) ≠ 0 := by
      intro h0
      refine hn ?_
      rw [coeff_smul, map_sub, sq, h0, coeff_smul, coeff_X_pow, if_neg h2, smul_zero, sub_zero,
        smul_zero]
    obtain ⟨i, -, i', -, rfl⟩ := exists_eq_pow_add_pow_of_coeff_mul_ne_zero h
    obtain ⟨e, j, -, h_eq⟩ := exists_pow_add_pow_eq p i i'
    exact ⟨e, Set.mem_univ e, j, h_eq⟩

end Sums

end New

end PrimePowerSeries

section SeriesCongruences

open MvPowerSeries WithPiTopology

namespace New

variable {R σ τ ι : Type*} [CommRing R]

/-- Modulo `π ∣ p` the binomial cross terms vanish. -/
lemma dvd_sum_pow_sub_sum {p : ℕ} [Fact p.Prime] {π : R} (hπ : π ∣ (p : R)) (t : Finset ι)
    (f : ι → R) (j : ℕ) : π ∣ (∑ i ∈ t, f i) ^ p ^ j - ∑ i ∈ t, f i ^ p ^ j := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero j (Fact.out : p.Prime).ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (f a) (∑ i ∈ s, f i) j
    have e : (f a + ∑ i ∈ s, f i) ^ p ^ j - (f a ^ p ^ j + ∑ i ∈ s, f i ^ p ^ j)
        = ((∑ i ∈ s, f i) ^ p ^ j - ∑ i ∈ s, f i ^ p ^ j)
          + (p : R) * (f a * (∑ i ∈ s, f i) * r) := by rw [hr]; ring
    rw [e]
    exact dvd_add ih (dvd_mul_of_dvd_left hπ _)

lemma C_dvd_iff_forall_dvd_coeff {π : R} {F : MvPowerSeries σ R} :
    C π ∣ F ↔ ∀ d : σ →₀ ℕ, π ∣ coeff d F := by
  refine ⟨fun ⟨G, hG⟩ d ↦ ⟨coeff d G, by rw [hG, coeff_C_mul]⟩, fun h ↦ ?_⟩
  choose g hg using h
  exact ⟨g, MvPowerSeries.ext fun d ↦ (hg d).trans (coeff_C_mul d g π).symm⟩

/-- Orders add under products, and each factor `Z x` has order at least one. -/
lemma degree_le_order_prod_pow {Z : σ → MvPowerSeries τ R}
    (hZ : ∀ x : σ, constantCoeff (Z x) = 0) (d : σ →₀ ℕ) :
    (d.degree : ℕ∞) ≤ (d.prod fun (x : σ) (k : ℕ) ↦ Z x ^ k).order := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a n f ha hn ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      Finsupp.prod_single_index (pow_zero _), map_add, Finsupp.degree_single, Nat.cast_add]
    exact le_trans (add_le_add (le_order_pow_of_constantCoeff_eq_zero n (hZ a)) ih) le_order_mul

/-- Each output coefficient is a sum over one fixed finite set of input coefficients. -/
lemma continuous_subst_of_constantCoeff_eq_zero [Finite σ] [TopologicalSpace R]
    [IsTopologicalRing R] {Z : σ → MvPowerSeries τ R} (hZ : ∀ x : σ, constantCoeff (Z x) = 0) :
    Continuous fun F : MvPowerSeries σ R ↦ F.subst Z := by
  refine continuous_pi fun m ↦ ?_
  change Continuous fun F : MvPowerSeries σ R ↦ coeff m (F.subst Z)
  simp only [coeff_subst (hasSubst_of_constantCoeff_zero hZ)]
  refine continuous_finsum (fun d ↦ (continuous_coeff R d).smul continuous_const)
    fun _ ↦ ⟨Set.univ, Filter.univ_mem,
      (Finsupp.finite_of_degree_le m.degree).subset fun d hd ↦ ?_⟩
  obtain ⟨F, hF, -⟩ := hd
  change d.degree ≤ m.degree
  by_contra h
  refine hF ?_
  have h0 : coeff m (d.prod fun x k ↦ Z x ^ k) = 0 :=
    coeff_of_lt_order ((Nat.cast_lt.2 (not_le.1 h)).trans_le (degree_le_order_prod_pow hZ d))
  change coeff d F • coeff m (d.prod fun x k ↦ Z x ^ k) = 0
  rw [h0, smul_zero]

lemma continuous_pderiv [TopologicalSpace R] [IsTopologicalRing R] (y : σ) :
    Continuous (pderiv y : MvPowerSeries σ R → MvPowerSeries σ R) := by
  refine continuous_pi fun d ↦ ?_
  change Continuous fun F : MvPowerSeries σ R ↦ coeff d (pderiv y F)
  simp only [coeff_pderiv]
  exact (continuous_coeff R _).mul continuous_const

lemma summable_of_finite_order_le [TopologicalSpace R] {f : ι → MvPowerSeries σ R}
    (hf : ∀ n : ℕ, {i : ι | (f i).order ≤ n}.Finite) : Summable f :=
  summable_iff_summable_coeff.2 fun d ↦
    summable_of_hasFiniteSupport ((hf d.degree).subset fun _ hi ↦ order_le hi)

lemma summable_smul_pow_pow [TopologicalSpace R] {p : ℕ} (hp : 1 < p) {G : ℕ → MvPowerSeries σ R}
    (hG : ∀ e : ℕ, ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (G e).order) (S : Set ℕ) (l : ℕ → ℕ → R) :
    Summable fun x : S × ℕ ↦ l x.1 x.2 • G x.1 ^ p ^ x.2 := by
  refine summable_iff_summable_coeff.2 fun d ↦ summable_of_hasFiniteSupport ?_
  have h_fin : {x : S × ℕ | (x.1 : ℕ) ≤ d.degree ∧ x.2 ≤ d.degree}.Finite :=
    ((Set.finite_Iic d.degree).preimage Subtype.val_injective.injOn).prod
      (Set.finite_Iic d.degree)
  refine h_fin.subset fun x hx ↦ ?_
  -- a nonzero coefficient forces `p^j (p^e + 1) ≤ |d|`
  have hbound : p ^ x.2 * (p ^ (x.1 : ℕ) + 1) ≤ d.degree := by
    by_contra h
    refine hx ?_
    have hord : ((p ^ x.2 * (p ^ (x.1 : ℕ) + 1) : ℕ) : ℕ∞) ≤ (G x.1 ^ p ^ x.2).order := by
      refine le_trans ?_ (le_order_pow _)
      rw [Nat.cast_mul, nsmul_eq_mul]
      exact mul_le_mul' le_rfl (hG _)
    have h0 : coeff d (G x.1 ^ p ^ x.2) = 0 :=
      coeff_of_lt_order ((Nat.cast_lt.2 (not_le.1 h)).trans_le hord)
    rw [coeff_smul, h0, mul_zero]
  have he : (x.1 : ℕ) < p ^ (x.1 : ℕ) := Nat.lt_pow_self hp
  have hj : x.2 < p ^ x.2 := Nat.lt_pow_self hp
  exact ⟨by nlinarith, by nlinarith⟩

variable {p : ℕ} [Fact p.Prime]

lemma dvd_iff_norm_le {x y : valRingCp p} : x ∣ y ↔ ‖(y : ℂ_[p])‖ ≤ ‖(x : ℂ_[p])‖ :=
  valRingCp.dvd_iff_norm_le x y

/-- The norm of a convergent sum is at most the largest norm of a term. -/
lemma dvd_of_hasSum {π a : valRingCp p} {f : ι → valRingCp p} (h_sum : HasSum f a)
    (hf : ∀ i : ι, π ∣ f i) : π ∣ a := by
  have h : HasSum (fun i ↦ (f i : ℂ_[p])) a :=
    h_sum.map (valRingCp p).subtype continuous_subtype_val
  rw [dvd_iff_norm_le, ← h.tsum_eq]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _)
    fun i ↦ dvd_iff_norm_le.1 (hf i)

lemma C_dvd_of_hasSum {π : valRingCp p} {F : MvPowerSeries σ (valRingCp p)}
    {f : ι → MvPowerSeries σ (valRingCp p)} (h_sum : HasSum f F) (hf : ∀ i : ι, C π ∣ f i) :
    C π ∣ F :=
  C_dvd_iff_forall_dvd_coeff.2 fun d ↦ dvd_of_hasSum (hasSum_iff_hasSum_coeff.1 h_sum d) fun i ↦
    C_dvd_iff_forall_dvd_coeff.1 (hf i) d

end New

end SeriesCongruences

section OneVariable

open PowerSeries

namespace New

lemma C_dvd_iff_dvd_coeff {R : Type*} [CommRing R] {π : R} {F : R⟦X⟧} :
    C π ∣ F ↔ ∀ n : ℕ, π ∣ coeff n F := by
  refine C_dvd_iff_forall_dvd_coeff.trans ⟨fun h n ↦ h (Finsupp.single () n), fun h m ↦ ?_⟩
  simpa only [coeff_def (s := m) rfl] using h (m ())

lemma dvd_sub_smul_of_dvd_sub {R : Type*} [CommRing R] {l : R} {D F G H : R⟦X⟧}
    (hF : D ∣ F - l • G) (hG : D ∣ G - H) : D ∣ F - l • H := by
  have e : F - l • H = (F - l • G) + l • (G - H) := by module
  rw [e, smul_eq_C_mul (G - H)]
  exact hF.add (hG.mul_left _)

/-- If `|x| > 1` then `|(1-t)x| = |x| > 1`, impossible; so `|x| ≤ 1` and `tx` is small. -/
lemma norm_sub_le_of_norm_one_sub_mul_sub_le {p : ℕ} [Fact p.Prime] {π t x a : ℂ_[p]}
    (hπ : ‖π‖ < 1) (ht : ‖t‖ ≤ ‖π‖) (ha : ‖a‖ ≤ 1) (hx : ‖(1 - t) * x - a‖ ≤ ‖π‖) :
    ‖x - a‖ ≤ ‖π‖ := by
  have ht1 : ‖t‖ < 1 := ht.trans_lt hπ
  have hx1 : ‖x‖ ≤ 1 := by
    by_contra h
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans (lt_of_not_ge h)
    have htx : ‖t * x‖ < ‖x‖ := by
      rw [norm_mul]
      exact mul_lt_of_lt_one_left hx0 ht1
    have e : x = ((1 - t) * x - a) + (a + t * x) := by ring
    have : ‖x‖ < ‖x‖ := by
      conv_lhs => rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · exact hx.trans_lt (hπ.trans (lt_of_not_ge h))
      · exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (ha.trans_lt (lt_of_not_ge h)) htx)
    exact lt_irrefl _ this
  have htx : ‖t * x‖ ≤ ‖π‖ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx1).trans ht
  have e : x - a = ((1 - t) * x - a) + t * x := by ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx htx)

end New

end OneVariable
