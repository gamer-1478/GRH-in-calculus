import Lib.CM.FormalGroup.IntegralParameter
import Lib.General.Algebra.AbsIntegrallyClosed

/-!
# Growth of coefficients of exponentials, logarithms and roots over `ℂ_p`

Model: a series is its coefficient sequence, "integral" means `‖aₙ‖ ≤ 1`. Identities are proved by
uniqueness for `y' = y h`, integrality by coefficient recursions and the ultrametric inequality, and
the general integral point by factoring one-variable polynomials into linear factors.
-/

section IntegralityPrinciple

namespace New.GaussNorm

open Polynomial Finset

variable {K : Type*} [Field K] [IsAlgClosed K] (v : Valuation K NNReal)

/-- Any number of points of the unit disc at mutual distance `1`: the next one is a root of
`∏ (X - tᵢ) = 1`. -/
lemma exists_separated (M : ℕ) : ∃ t : Fin M → K, (∀ i, v (t i) ≤ 1) ∧
    ∀ i j, i ≠ j → v (t i - t j) = 1 := by
  induction M with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ M ih =>
    obtain ⟨t, ht, hsep⟩ := ih
    have new : ∃ z : K, v z ≤ 1 ∧ ∀ i, v (z - t i) = 1 := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · exact ⟨0, by simp, fun i ↦ i.elim0⟩
      set P : K[X] := ∏ i, (X - C (t i)) with hP
      have hdeg : P.degree = M := by
        rw [hP, degree_prod]; simp
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (P - 1) (by
        rw [degree_sub_eq_left_of_degree_lt (by rw [degree_one, hdeg]; exact_mod_cast hM), hdeg]
        exact_mod_cast hM.ne')
      have hprod : ∏ i, v (z - t i) = 1 := by
        have h : P.eval z = 1 := by
          rw [IsRoot, eval_sub, eval_one, sub_eq_zero] at hz; exact hz
        rw [hP, eval_prod] at h
        simpa [map_prod] using congrArg v h
      have hz1 : v z ≤ 1 := by
        by_contra h
        have h1 : 1 < v z := lt_of_not_ge h
        have each (i : Fin M) : v (z - t i) = v z :=
          v.map_sub_eq_of_lt_left ((ht i).trans_lt h1)
        rw [Finset.prod_congr rfl fun i _ ↦ each i, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin] at hprod
        exact (one_lt_pow₀ h1 hM.ne').ne' hprod
      have hle (i : Fin M) : v (z - t i) ≤ 1 := (v.map_sub _ _).trans (max_le hz1 (ht i))
      refine ⟨z, hz1, fun i ↦ le_antisymm (hle i) ?_⟩
      rw [← hprod, ← Finset.mul_prod_erase _ _ (mem_univ i)]
      exact mul_le_of_le_one_right zero_le (Finset.prod_le_one' fun j _ ↦ hle j)
    obtain ⟨z, hz, hzt⟩ := new
    refine ⟨Fin.cons z t, fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · cases i using Fin.cases <;> simp [hz, ht]
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact absurd rfl hij
    · simpa using hzt _
    · rw [Fin.cons_succ, Fin.cons_zero, v.map_sub_swap]; exact hzt _
    · simpa using hsep _ _ (fun h ↦ hij (by rw [h]))

/-- A point of the unit disc as far as possible from each of finitely many roots. -/
lemma exists_far (roots : Finset K) : ∃ t : K, v t ≤ 1 ∧ ∀ r ∈ roots, v (t - r) = max 1 (v r) := by
  classical
  obtain ⟨t, ht, hsep⟩ := exists_separated v (roots.card + 1)
  have le (i) (r : K) : v (t i - r) ≤ max 1 (v r) :=
    (v.map_sub _ _).trans (max_le_max (ht i) le_rfl)
  by_contra h
  push Not at h
  choose r hr hne using fun i ↦ h (t i) (ht i)
  have hr1 (i) : v (r i) ≤ 1 ∧ v (t i - r i) < 1 := by
    have hlt := lt_of_le_of_ne (le i (r i)) (hne i)
    rcases le_or_gt (v (r i)) 1 with h1 | h1
    · exact ⟨h1, by rwa [max_eq_left h1] at hlt⟩
    · rw [v.map_sub_eq_of_lt_right ((ht i).trans_lt h1), max_eq_right h1.le] at hlt
      exact absurd hlt (lt_irrefl _)
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (univ : Finset (Fin (roots.card + 1)))) (t := roots) (by simp) fun i _ ↦ hr i
  have e : t i - t j = (t i - r i) - (t j - r j) := by rw [heq]; ring
  have : v (t i - t j) < 1 := e ▸ (v.map_sub _ _).trans_lt (max_lt (hr1 i).2 (hr1 j).2)
  exact this.ne (hsep i j hij)

/-- Every coefficient of `∏ (X - r)` is at most `∏ max(1, |r|)`. -/
lemma val_coeff_prod_le (s : Multiset K) (k : ℕ) :
    v ((s.map fun r ↦ X - C r).prod.coeff k) ≤ (s.map fun r ↦ max 1 (v r)).prod := by
  induction s using Multiset.induction_on generalizing k with
  | empty => by_cases h : k = 0 <;> simp [coeff_one, h]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, sub_mul,
      coeff_sub, coeff_C_mul]
    refine (v.map_sub _ _).trans (max_le ?_ ?_)
    · refine le_trans ?_ (le_mul_of_one_le_left zero_le (le_max_left _ _))
      cases k with
      | zero => simp
      | succ k => rw [coeff_X_mul]; exact ih k
    · rw [map_mul]; exact mul_le_mul' (le_max_right _ _) (ih k)

/-- Far from the roots, `|q(t)|` dominates every coefficient of `q`. -/
lemma val_coeff_le_val_eval_of_far (q : K[X]) {t : K}
    (ht : ∀ r ∈ q.roots, v (t - r) = max 1 (v r)) (k : ℕ) : v (q.coeff k) ≤ v (q.eval t) := by
  have hq := (IsAlgClosed.splits q).eq_prod_roots
  have h1 : v (q.coeff k) ≤ v q.leadingCoeff * (q.roots.map fun r ↦ max 1 (v r)).prod := by
    conv_lhs => rw [hq]
    rw [coeff_C_mul, map_mul]
    exact mul_le_mul' le_rfl (val_coeff_prod_le v _ k)
  have h2 : v (q.eval t) = v q.leadingCoeff * (q.roots.map fun r ↦ max 1 (v r)).prod := by
    conv_lhs => rw [hq]
    rw [eval_mul, eval_C, map_mul, eval_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    exact congrArg (fun m ↦ v q.leadingCoeff * Multiset.prod m)
      (Multiset.map_congr rfl fun r hr ↦ by simpa using ht r hr)
  exact h2 ▸ h1

end New.GaussNorm

open MvPolynomial Finset in
/-- An integral point where finitely many polynomials are as large as all their coefficients:
substitute `y_j = t^{N^j}`, which keeps all coefficients apart, and take `t` far from all roots. -/
lemma New.exists_val_coeff_le_val_eval {K σ : Type*} {n : ℕ} [Field K] [IsAlgClosed K]
    (v : Valuation K NNReal) (f : Fin n → MvPolynomial σ K) :
    ∃ y : σ → v.valuationSubring,
      ∀ (i : Fin n) (m : σ →₀ ℕ),
        v ((f i).coeff m) ≤ v (eval (algebraMap v.valuationSubring K ∘ y) (f i)) := by
  classical
  let V : Finset σ := univ.biUnion fun i ↦ (f i).vars
  let N : ℕ := univ.sup (fun i ↦ (f i).totalDegree) + 1
  let idx : V ≃ Fin V.card := V.equivFin
  let e : σ → ℕ := fun j ↦ if h : j ∈ V then N ^ (idx ⟨j, h⟩ : ℕ) else 0
  let code : (σ →₀ ℕ) → ℕ := fun d ↦ ∑ j ∈ d.support, e j * d j
  let q : Fin n → Polynomial K := fun i ↦
    ∑ d ∈ (f i).support, Polynomial.C ((f i).coeff d) * Polynomial.X ^ code d
  have hsub (i) (d) (hd : d ∈ (f i).support) : d.support ⊆ V := fun j hj ↦
    mem_biUnion.2 ⟨i, mem_univ i, (mem_vars j).2 ⟨d, hd, hj⟩⟩
  have hsmall (i) (d) (hd : d ∈ (f i).support) (j : σ) : d j < N := by
    have h1 : d j ≤ d.sum fun _ a ↦ a := by
      by_cases hj : j ∈ d.support
      · exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
      · simp [Finsupp.notMem_support_iff.1 hj]
    have h2 := le_totalDegree hd
    have h3 : (f i).totalDegree ≤ univ.sup (fun i ↦ (f i).totalDegree) :=
      le_sup (f := fun i ↦ (f i).totalDegree) (mem_univ i)
    omega
  -- base `N` digits determine the number
  have code_eq (d : σ →₀ ℕ) (hd : d.support ⊆ V) (h : ∀ j, d j < N) :
      code d = (finFunctionFinEquiv fun k ↦ (⟨d (idx.symm k), h _⟩ : Fin N) : ℕ) := by
    have h1 : code d = ∑ j ∈ V, e j * d j :=
      sum_subset hd fun j _ hj ↦ by rw [Finsupp.notMem_support_iff.1 hj, mul_zero]
    rw [h1, finFunctionFinEquiv_apply, ← sum_coe_sort V]
    refine Fintype.sum_equiv idx _ _ fun j ↦ ?_
    simp [e, j.2, mul_comm]
  have code_inj (i) (d) (hd : d ∈ (f i).support) (d') (hd' : d' ∈ (f i).support)
      (h : code d = code d') : d = d' := by
    rw [code_eq d (hsub i d hd) (hsmall i d hd), code_eq d' (hsub i d' hd') (hsmall i d' hd')] at h
    have h' := finFunctionFinEquiv.injective (Fin.ext h)
    refine Finsupp.ext fun j ↦ ?_
    by_cases hj : j ∈ V
    · simpa using congrArg Fin.val (congrFun h' (idx ⟨j, hj⟩))
    · rw [Finsupp.notMem_support_iff.1 fun c ↦ hj (hsub i d hd c),
        Finsupp.notMem_support_iff.1 fun c ↦ hj (hsub i d' hd' c)]
  obtain ⟨t, ht, hfar⟩ := New.GaussNorm.exists_far v (univ.biUnion fun i ↦ (q i).roots.toFinset)
  refine ⟨fun j ↦ ⟨t ^ e j, (Valuation.mem_valuationSubring_iff _ _).2
    (by rw [map_pow]; exact pow_le_one₀ zero_le ht)⟩, fun i m ↦ ?_⟩
  have heval : eval (algebraMap v.valuationSubring K ∘ fun j ↦
      (⟨t ^ e j, (Valuation.mem_valuationSubring_iff _ _).2
        (by rw [map_pow]; exact pow_le_one₀ zero_le ht)⟩ : v.valuationSubring)) (f i)
      = (q i).eval t := by
    rw [eval_eq]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine sum_congr rfl fun d _ ↦ ?_
    simp only [code, ← prod_pow_eq_pow_sum, pow_mul]
    rfl
  rw [heval]
  by_cases hm : m ∈ (f i).support
  swap
  · simp [MvPolynomial.notMem_support_iff.1 hm]
  have hc : (q i).coeff (code m) = (f i).coeff m := by
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [sum_eq_single m (fun d hd hne ↦ if_neg fun h ↦ hne (code_inj i d hd m hm h.symm))
      (fun h ↦ absurd hm h), if_pos rfl]
  rw [← hc]
  exact New.GaussNorm.val_coeff_le_val_eval_of_far v (q i)
    (fun r hr ↦ hfar r (mem_biUnion.2 ⟨i, mem_univ i, Multiset.mem_toFinset.2 hr⟩)) _

end IntegralityPrinciple

section SeriesBounds

open PowerSeries IsUltrametricDist

namespace New
variable {p : ℕ} [Fact p.Prime]

lemma derivative_expSubst {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) :
    d⁄dX (expSubst g) = expSubst g * d⁄dX g := by
  rw [expSubst, derivative_subst (.of_constantCoeff_zero' hg_zero), derivative_exp]

lemma constantCoeff_expSubst {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) :
    constantCoeff (expSubst g) = 1 :=
  (constantCoeff_subst_eq hg_zero).trans constantCoeff_exp

lemma constantCoeff_smul_sub_rescale {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0)
    (s δ : ℂ_[p]) : constantCoeff (s • g - rescale δ g) = 0 := by
  simp [constantCoeff_rescale, hg_zero]

/-- `y' = y h` is a recursion for the coefficients, so `y(0)` determines `y`. -/
lemma eq_of_derivative_eq_mul {y z h : ℂ_[p]⟦X⟧} (hy : d⁄dX y = y * h) (hz : d⁄dX z = z * h)
    (h0 : constantCoeff y = constantCoeff z) : y = z := by
  have hd : d⁄dX (y - z) = (y - z) * h := by rw [map_sub, hy, hz, sub_mul]
  have key : ∀ n, coeff n (y - z) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => rw [coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
      | succ n =>
        have h1 := congrArg (coeff n) hd
        have h2 : coeff n ((y - z) * h) = 0 := by
          rw [coeff_mul]
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
          rw [ih x.1 (by omega), zero_mul]
        rw [h2, coeff_derivative] at h1
        exact (mul_eq_zero.1 h1).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
  exact sub_eq_zero.1 (PowerSeries.ext fun n ↦ by rw [key n, map_zero])

/-- The logarithmic derivative `f (log f)' = f'`: from `(1+t) · d/dt log(1+t) = 1`. -/
lemma mul_derivative_logOf {f : ℂ_[p]⟦X⟧} (hf : constantCoeff f = 1) :
    f * d⁄dX (logOf f) = d⁄dX f := by
  have hs : HasSubst (f - 1) := .of_constantCoeff_zero' (by rw [map_sub, hf, map_one, sub_self])
  have geom : (1 + X) * d⁄dX (log ℂ_[p]) = 1 := by
    refine PowerSeries.ext fun n ↦ ?_
    rw [add_mul, one_mul, map_add, derivative_log]
    cases n with
    | zero => simp
    | succ n => simp [coeff_succ_X_mul, pow_succ, coeff_one]
  have h := congrArg (substAlgHom hs) geom
  rw [map_mul, map_add, map_one, substAlgHom_X, add_sub_cancel, coe_substAlgHom] at h
  rw [logOf_eq, derivative_subst hs, map_sub, Derivation.map_one_eq_zero, sub_zero, ← mul_assoc,
    h, one_mul]

/-- `log (exp g) = g`: the derivatives agree after cancelling `exp g`. -/
lemma logOf_expSubst {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) :
    logOf (expSubst g) = g := by
  have h1 : constantCoeff (expSubst g) = 1 := constantCoeff_expSubst hg_zero
  have hne : (expSubst g : ℂ_[p]⟦X⟧) ≠ 0 := fun h ↦ by rw [h, map_zero] at h1; exact zero_ne_one h1
  refine derivative.ext (mul_left_cancel₀ hne ?_) (by rw [constantCoeff_logOf h1, hg_zero])
  rw [mul_derivative_logOf h1, derivative_expSubst hg_zero]

/-- `exp (log f) = f`: both solve `y' = y (log f)'`, `y(0) = 1`. -/
lemma expSubst_logOf {f : ℂ_[p]⟦X⟧} (hf : constantCoeff f = 1) : expSubst (logOf f) = f := by
  have h0 : constantCoeff (logOf f) = 0 := constantCoeff_logOf hf
  exact eq_of_derivative_eq_mul (derivative_expSubst h0) (mul_derivative_logOf hf).symm
    ((constantCoeff_expSubst h0).trans hf.symm)

section Bounds

/-- Cauchy products: coefficient bounds multiply. -/
lemma norm_coeff_mul_le {σ : Type} {g h : MvPowerSeries σ ℂ_[p]} {l : ℕ} {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ r)
    (hh : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖h.coeff m‖ ≤ s) (m : σ →₀ ℕ) (hm : m.degree ≤ l) :
    ‖(g * h).coeff m‖ ≤ r * s := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun x hx ↦ ?_
  have hd : x.1.degree + x.2.degree = m.degree := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  rw [norm_mul]
  exact mul_le_mul (hg _ (by omega)) (hh _ (by omega)) (norm_nonneg _) hr

lemma norm_coeff_pow_le {σ : Type} {g : MvPowerSeries σ ℂ_[p]} {l : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ r) (j : ℕ)
    {m : σ →₀ ℕ} (hm : m.degree ≤ l) : ‖(g ^ j).coeff m‖ ≤ r ^ j := by
  classical
  revert m
  induction j with
  | zero =>
    intro m _
    rw [pow_zero, pow_zero, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    intro m hm
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_le (pow_nonneg hr j) hr (fun _ h ↦ ih h) hg m hm

/-- Composition: each of the finitely many terms `f_j (g^j)_m` is at most `s`. -/
lemma norm_coeff_subst_le {σ : Type} {g : MvPowerSeries σ ℂ_[p]} {l : ℕ} {r s : ℝ}
    {f : ℂ_[p]⟦X⟧} (hg_zero : g.constantCoeff = 0) (hr : 0 ≤ r)
    (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ r) (hf : ∀ j : ℕ, ‖coeff j f‖ * r ^ j ≤ s)
    {m : σ →₀ ℕ} (hm : m.degree ≤ l) : ‖(f.subst g).coeff m‖ ≤ s := by
  have hs : 0 ≤ s := (mul_nonneg (norm_nonneg _) (pow_nonneg hr 0)).trans (hf 0)
  have ha : PowerSeries.HasSubst g := .of_constantCoeff_zero hg_zero
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f m)]
  refine norm_sum_le_of_forall_le_of_nonneg hs fun j _ ↦ ?_
  rw [smul_eq_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left (norm_coeff_pow_le hr hg j hm) (norm_nonneg _)).trans (hf j)

/-- `exp g` is integral when `v(g) ≥ 1/(p-1)`, by Legendre's bound on `v(j!)`. -/
lemma norm_coeff_expSubst_le_one {σ : Type} {g : MvPowerSeries σ ℂ_[p]}
    (hg_zero : g.constantCoeff = 0) {l : ℕ}
    (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {m : σ →₀ ℕ} (hm : m.degree ≤ l) : ‖(expSubst g).coeff m‖ ≤ 1 := by
  refine norm_coeff_subst_le hg_zero (by positivity) hg (fun j ↦ ?_) hm
  have h : ((p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) ^ j ≤ ‖(j.factorial : ℂ_[p])‖ := by
    rw [← Real.rpow_mul_natCast p.cast_nonneg, neg_mul, one_div_mul_eq_div]
    exact rpow_le_norm_factorial
  rw [coeff_exp, one_div, map_inv₀, map_natCast, norm_inv, inv_mul_eq_div]
  exact div_le_one_of_le₀ h (norm_nonneg _)

end Bounds

lemma norm_coeff_pow_le_of_lt {g : ℂ_[p]⟦X⟧} {l : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hg : ∀ n < l, ‖coeff n g‖ ≤ r) (j : ℕ) {n : ℕ} (hn : n < l) : ‖coeff n (g ^ j)‖ ≤ r ^ j := by
  refine norm_coeff_pow_le (l := n) hr (fun m hm ↦ ?_) j (Finsupp.degree_single () n).le
  rw [Finsupp.unique_single m] at hm ⊢
  exact hg _ (by simpa using hm.trans_lt hn)

lemma norm_coeff_subst_le_of_lt {f g : ℂ_[p]⟦X⟧} {l : ℕ} {r s : ℝ}
    (hg_zero : constantCoeff g = 0) (hr : 0 ≤ r) (hg : ∀ n < l, ‖coeff n g‖ ≤ r)
    (hf : ∀ j : ℕ, ‖coeff j f‖ * r ^ j ≤ s) {n : ℕ} (hn : n < l) : ‖coeff n (f.subst g)‖ ≤ s := by
  refine norm_coeff_subst_le (l := n) hg_zero hr (fun m hm ↦ ?_) hf (Finsupp.degree_single () n).le
  rw [Finsupp.unique_single m] at hm ⊢
  exact hg _ (by simpa using hm.trans_lt hn)

/-- Dominant term: with `x = X² + ⋯`, at the first largest `Rᵢ` the coefficient of degree `2i` of
`R(x)` has exactly the size of `Rᵢ`. -/
lemma norm_coeff_le_of_aeval {x : ℂ_[p]⟦X⟧} {l : ℕ} {s : ℝ} (h_dvd : X ^ 2 ∣ x)
    (h_two : coeff 2 x = 1) (hx : ∀ n < l, ‖coeff n x‖ ≤ 1) {R : Polynomial ℂ_[p]}
    (hR : ∀ n < l, ‖coeff n (R.aeval x)‖ ≤ s) {i : ℕ} (hi : 2 * i < l) : ‖R.coeff i‖ ≤ s := by
  obtain ⟨u, hu⟩ := h_dvd
  have hu1 : constantCoeff u = 1 := by
    rw [hu, coeff_X_pow_mul'] at h_two
    simpa using h_two
  have low (k j : ℕ) (h : k < j) : coeff (2 * k) (x ^ j) = 0 := by
    rw [hu, mul_pow, ← pow_mul, coeff_X_pow_mul', if_neg (by omega)]
  have lead (k : ℕ) : coeff (2 * k) (x ^ k) = 1 := by
    rw [hu, mul_pow, ← pow_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_pow, hu1, one_pow]
  let I := Finset.range ((l + 1) / 2)
  have memI (k : ℕ) : k ∈ I ↔ 2 * k < l := by simp [I]; omega
  obtain ⟨i₀, hi₀, hmax⟩ := I.exists_max_image (fun k ↦ ‖R.coeff k‖) ⟨i, (memI i).2 hi⟩
  refine (hmax i ((memI i).2 hi)).trans (le_of_not_gt fun hbig ↦ ?_)
  set M := ‖R.coeff i₀‖ with hM
  have hs : 0 ≤ s := (norm_nonneg _).trans (hR _ ((memI i).2 hi))
  have hM0 : 0 < M := hs.trans_lt hbig
  let J := I.filter fun k ↦ ‖R.coeff k‖ = M
  have hJ : J.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀, rfl⟩⟩
  set k := J.min' hJ with hk
  obtain ⟨hkI, hkM⟩ := Finset.mem_filter.1 (J.min'_mem hJ)
  rw [← hk] at hkI hkM
  have hkl := (memI k).1 hkI
  have expand : coeff (2 * k) (R.aeval x) =
      ∑ j ∈ Finset.range k, R.coeff j * coeff (2 * k) (x ^ j) + R.coeff k := by
    rw [Polynomial.aeval_eq_sum_range' (n := R.natDegree + k + 1) (by omega), map_sum]
    simp only [coeff_smul]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ R.natDegree + k + 1))
      fun j _ hj ↦ by rw [low k j (by simpa using hj), mul_zero],
      Finset.sum_range_succ, lead, mul_one]
  have hsmall : ‖∑ j ∈ Finset.range k, R.coeff j * coeff (2 * k) (x ^ j)‖ < M := by
    obtain ⟨j, hj, hle⟩ := exists_norm_finset_sum_le (Finset.range k)
      fun j ↦ R.coeff j * coeff (2 * k) (x ^ j)
    rcases (Finset.range k).eq_empty_or_nonempty with he | hne
    · rwa [he, Finset.sum_empty, norm_zero]
    have hjk : j < k := Finset.mem_range.1 (hj hne)
    have hjI : j ∈ I := (memI j).2 (by omega)
    have hjM : ‖R.coeff j‖ < M := lt_of_le_of_ne (hmax j hjI) fun h ↦
      absurd (J.min'_le j (Finset.mem_filter.2 ⟨hjI, h⟩)) (not_le.2 hjk)
    refine hle.trans_lt (lt_of_le_of_lt ?_ hjM)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((norm_coeff_pow_le_of_lt zero_le_one hx j hkl).trans_eq (one_pow j))
  have h := hR _ hkl
  rw [expand, norm_add_eq_max_of_norm_ne_norm (by rw [hkM]; exact hsmall.ne), hkM,
    max_eq_right hsmall.le] at h
  exact absurd h (not_le.2 hbig)

/-- Legendre: `(p-1) v_p((j+1)!) < j+1`. -/
lemma norm_pow_le_norm_factorial_succ {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) (j : ℕ) :
    ‖c‖ ^ j ≤ ‖((j + 1).factorial : ℂ_[p])‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hv : (p - 1) * padicValNat p (j + 1).factorial < j + 1 :=
    sub_one_mul_padicValNat_factorial_lt_of_ne_zero p j.succ_ne_zero
  have hv' : ((p : ℝ) - 1) * padicValNat p (j + 1).factorial ≤ j := by
    have h : (((p - 1) * padicValNat p (j + 1).factorial : ℕ) : ℝ) ≤ j := by
      exact_mod_cast Nat.lt_succ_iff.1 hv
    rwa [Nat.cast_mul, Nat.cast_pred (Fact.out : p.Prime).pos] at h
  rw [norm_natCast_eq_inv_pow_padicValNat (j + 1).factorial_ne_zero, inv_pow, ← Real.rpow_natCast
    (p : ℝ), ← Real.rpow_neg p.cast_nonneg]
  calc ‖c‖ ^ j ≤ ((p : ℝ) ^ (-(1 / (p - 1)) : ℝ)) ^ j := pow_le_pow_left₀ (norm_nonneg _) hc j
    _ = (p : ℝ) ^ (-(j / (p - 1)) : ℝ) := by
        rw [← Real.rpow_mul_natCast p.cast_nonneg, neg_mul, one_div_mul_eq_div]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1.le (neg_le_neg (by
        rw [le_div_iff₀' (sub_pos.2 hp1)]; exact hv'))

lemma norm_pow_le_norm_succ {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) (j : ℕ) :
    ‖c‖ ^ j ≤ ‖((j + 1 : ℕ) : ℂ_[p])‖ := by
  refine (norm_pow_le_norm_factorial_succ hc j).trans ?_
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one ℂ_[p] j.factorial)

lemma norm_coeff_expSubst_sub_one_le {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) {l : ℕ} (hg : ∀ n < l, ‖coeff n g‖ ≤ ‖c‖)
    {n : ℕ} (hn : n < l) : ‖coeff n (expSubst g - 1)‖ ≤ ‖c‖ := by
  have hs : HasSubst g := .of_constantCoeff_zero' hg_zero
  have e : expSubst g - 1 = (exp ℂ_[p] - 1).subst g := by
    rw [subst_sub hs, ← coe_substAlgHom hs, map_one]
  rw [e]
  refine norm_coeff_subst_le_of_lt hg_zero (norm_nonneg c) hg (fun j ↦ ?_) hn
  cases j with
  | zero => simp
  | succ j =>
    have h := div_le_one_of_le₀ (norm_pow_le_norm_factorial_succ hc j) (norm_nonneg _)
    have e' : ‖coeff (j + 1) (exp ℂ_[p] - 1)‖ * ‖c‖ ^ (j + 1)
        = ‖c‖ ^ j / ‖((j + 1).factorial : ℂ_[p])‖ * ‖c‖ := by
      rw [map_sub, coeff_one, if_neg j.succ_ne_zero, sub_zero, coeff_exp, one_div, map_inv₀,
        map_natCast, norm_inv, pow_succ]
      ring
    rw [e']
    exact mul_le_of_le_one_left (norm_nonneg c) h

lemma inv_smul_rescale_log_mem {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) :
    c⁻¹ • rescale c (log ℂ_[p]) ∈ seriesToCp.range := by
  rw [mem_range_seriesToCp]
  intro n
  cases n with
  | zero => simp
  | succ j =>
    have h := div_le_one_of_le₀ (norm_pow_le_norm_succ hc j) (norm_nonneg _)
    have e : ‖coeff (j + 1) (c⁻¹ • rescale c (log ℂ_[p]))‖
        = (‖c‖⁻¹ * ‖c‖) * (‖c‖ ^ j / ‖((j + 1 : ℕ) : ℂ_[p])‖) := by
      simp [coeff_rescale, coeff_log, pow_succ, div_eq_mul_inv, mul_assoc, mul_left_comm]
    rw [e]
    exact mul_le_one₀ (inv_mul_le_one_of_le₀ le_rfl (norm_nonneg c)) (by positivity) h

/-- The root `exp(log(1+X)/m)` has integral coefficients: `bᵐ = 1 + X` reads
`m bₙ + (coefficient of the lower terms) = δ`, and `m` is a unit. -/
lemma exists_pow_eq_one_add_X {m : ℕ} (hm : p.Coprime m) :
    ∃ b : ℂ_[p]⟦X⟧, b ∈ seriesToCp.range ∧ constantCoeff b = 1 ∧ b ^ m = 1 + X := by
  have hm0 : m ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hm)
  have hmC : (m : ℂ_[p]) ≠ 0 := by exact_mod_cast hm0
  set g : ℂ_[p]⟦X⟧ := (m : ℂ_[p])⁻¹ • log ℂ_[p] with hg
  have hg0 : constantCoeff g = 0 := by simp [hg]
  set b : ℂ_[p]⟦X⟧ := expSubst g with hb
  have hb0 : constantCoeff b = 1 := constantCoeff_expSubst hg0
  have hpow : b ^ m = 1 + X := by
    have hsum : ∑ _k ∈ Finset.range m, g = logOf (1 + X) := by
      rw [Finset.sum_const, Finset.card_range, hg, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul,
        mul_inv_cancel₀ hmC, one_smul, logOf_eq, add_sub_cancel_left, PowerSeries.X_subst]
    have h := expSubst_sum (p := p) (t := Finset.range m) (a := fun _ ↦ g) (fun _ ↦ hg0)
    rw [Finset.prod_const, Finset.card_range, hsum] at h
    exact h.symm.trans (expSubst_logOf (by simp))
  refine ⟨b, mem_range_seriesToCp.2 fun n ↦ ?_, hb0, hpow⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [coeff_zero_eq_constantCoeff_apply, hb0, norm_one]
    set T : ℂ_[p]⟦X⟧ := ∑ k ∈ Finset.range n, monomial k (coeff k b) with hT
    have cT (k : ℕ) : coeff k T = if k < n then coeff k b else 0 := by
      simp [hT, coeff_monomial]
    have hT0 : constantCoeff T = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, cT, if_pos hn, coeff_zero_eq_constantCoeff_apply,
        hb0]
    obtain ⟨w, hw⟩ : X ^ n ∣ b - T := X_pow_dvd_iff.2 fun k hk ↦ by
      rw [map_sub, cT, if_pos hk, sub_self]
    have hwn : constantCoeff w = coeff n b := by
      have h := congrArg (coeff n) hw
      rw [map_sub, cT, if_neg (lt_irrefl n), sub_zero, coeff_X_pow_mul', if_pos le_rfl,
        Nat.sub_self, coeff_zero_eq_constantCoeff_apply] at h
      exact h.symm
    have hdiff : coeff n (b ^ m) - coeff n (T ^ m) = m * coeff n b := by
      rw [← map_sub, ← (Commute.all b T).geom_sum₂_mul, hw, mul_left_comm, coeff_X_pow_mul',
        if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, hwn, map_sum]
      simp [hb0, hT0]
    have h1 : ‖coeff n (1 + X : ℂ_[p]⟦X⟧)‖ ≤ 1 := by
      rw [map_add, coeff_one, coeff_X, if_neg hn.ne', zero_add]
      split_ifs <;> simp
    have h2 : ‖coeff n (T ^ m)‖ ≤ 1 := by
      refine (norm_coeff_pow_le_of_lt (l := n + 1) zero_le_one (fun k _ ↦ ?_) m
        (Nat.lt_succ_self n)).trans_eq (one_pow m)
      rw [cT]
      split_ifs with hk
      · exact ih k hk
      · simp
    have h3 : ‖(m : ℂ_[p]) * coeff n b‖ ≤ 1 := by
      rw [← hdiff, hpow, sub_eq_add_neg]
      exact (norm_add_le_max _ _).trans (max_le h1 (by rwa [norm_neg]))
    rwa [norm_mul, Nat.Coprime.norm_natCast_eq_one hm ℂ_[p], one_mul] at h3

/-- `f' = f · F'/(mF)` with `F = fᵐ`, so `F` determines `f` up to its value at `0`. -/
lemma eq_of_pow_eq_pow_of_constantCoeff_eq_one {f g : ℂ_[p]⟦X⟧} {m : ℕ} (hm : m ≠ 0)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (h_pow : f ^ m = g ^ m) : f = g := by
  have hmC : (m : ℂ_[p]) ≠ 0 := by exact_mod_cast hm
  have ode (z : ℂ_[p]⟦X⟧) (hz : constantCoeff z = 1) :
      d⁄dX z = z * (d⁄dX (z ^ m) * (C (m : ℂ_[p]) * z ^ m)⁻¹) := by
    have h1 : constantCoeff (C (m : ℂ_[p]) * z ^ m) ≠ 0 := by simpa [hz] using hmC
    have h2 : z * d⁄dX (z ^ m) = (C (m : ℂ_[p]) * z ^ m) * d⁄dX z := by
      have hz' : z ^ (m - 1) * z = z ^ m := pow_sub_one_mul hm z
      rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_natCast, ← hz']
      ring
    rw [← mul_assoc, h2, mul_right_comm, PowerSeries.mul_inv_cancel _ h1, one_mul]
  refine eq_of_derivative_eq_mul (ode f hf) ?_ (hf.trans hg.symm)
  rw [h_pow]; exact ode g hg

namespace IsSeriesGenerator

/-- Composition can be done before substituting `T`: `f(G(T)) = (f∘G)(T)`. -/
lemma subst_mem {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧} (hB : IsSeriesGenerator B T)
    {f h : ℂ_[p]⟦X⟧} (hf : f ∈ seriesToCp.range) (hh : h ∈ B) (hh_zero : constantCoeff h = 0) :
    f.subst h ∈ B := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, hG⟩ := (hB.mem_iff h).1 hh
  have hT : PowerSeries.HasSubst T := .of_constantCoeff_zero' hB.constantCoeff_eq_zero
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    have h1 := hh_zero
    rw [hG, constantCoeff_subst_eq hB.constantCoeff_eq_zero] at h1
    exact Subtype.ext h1
  have hGs : PowerSeries.HasSubst G := .of_constantCoeff_zero' hG0
  have hmG : PowerSeries.HasSubst (seriesToCp G : ℂ_[p]⟦X⟧) := by
    refine .of_constantCoeff_zero' ?_
    change (valRingCp p).subtype (PowerSeries.constantCoeff G) = 0
    rw [hG0, map_zero]
  refine (hB.mem_iff _).2 ⟨F.subst G, ?_⟩
  have hmap : (seriesToCp (F.subst G) : ℂ_[p]⟦X⟧) =
      (seriesToCp F : ℂ_[p]⟦X⟧).subst (seriesToCp G : ℂ_[p]⟦X⟧) :=
    PowerSeries.map_subst hGs (valRingCp p).subtype F
  rw [hmap, hG, subst_comp_subst_apply hmG hT]

/-- Take logarithms: `g = (log(1 + cX)/c)(H)`. -/
lemma mem_of_expSubst_smul_eq {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) {c : ℂ_[p]} (hc_ne : c ≠ 0)
    (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {g H : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0)
    (hH : H ∈ B) (h_exp : expSubst (c • g) = 1 + c • H) : g ∈ B := by
  have hcg : constantCoeff (c • g) = 0 := by simp [hg_zero]
  have hH0 : constantCoeff H = 0 := by
    have h := constantCoeff_expSubst hcg
    rw [h_exp, map_add, map_one, add_eq_left, constantCoeff_smul] at h
    exact (smul_eq_zero.1 h).resolve_left hc_ne
  have hs : HasSubst H := .of_constantCoeff_zero' hH0
  have key : c • g = (rescale c (log ℂ_[p])).subst H := by
    rw [subst_rescale_eq_subst_smul _ hs, ← logOf_expSubst hcg, h_exp, logOf_eq,
      add_sub_cancel_left]
  have h_log : (c⁻¹ • rescale c (log ℂ_[p])).subst H = g := by
    rw [subst_smul hs, ← key, inv_smul_smul₀ hc_ne]
  exact h_log ▸ hB.subst_mem (inv_smul_rescale_log_mem hc) hH hH0

/-- `exp g` is the `m`-th root series evaluated at `(exp g)^m - 1`. -/
lemma expSubst_mem_of_pow_mem {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) {m : ℕ} (hm : p.Coprime m) {g : ℂ_[p]⟦X⟧}
    (hg_zero : constantCoeff g = 0) (h_pow : expSubst g ^ m ∈ B) : expSubst g ∈ B := by
  obtain ⟨b, hb_mem, hb1, hbm⟩ := exists_pow_eq_one_add_X hm
  have hm0 : m ≠ 0 := fun h ↦ (Fact.out : p.Prime).ne_one (by simpa [h] using hm)
  have hu0 : constantCoeff (expSubst g ^ m - 1 : ℂ_[p]⟦X⟧) = 0 := by
    rw [map_sub, map_pow, constantCoeff_expSubst hg_zero, one_pow, map_one, sub_self]
  have hs : HasSubst (expSubst g ^ m - 1 : ℂ_[p]⟦X⟧) := .of_constantCoeff_zero' hu0
  have h_root : b.subst (expSubst g ^ m - 1 : ℂ_[p]⟦X⟧) = expSubst g := by
    refine eq_of_pow_eq_pow_of_constantCoeff_eq_one hm0 ((constantCoeff_subst_eq hu0).trans hb1)
      (constantCoeff_expSubst hg_zero) ?_
    rw [← subst_pow hs, hbm, ← coe_substAlgHom hs, map_add, map_one, substAlgHom_X,
      add_sub_cancel]
  exact h_root ▸ hB.subst_mem hb_mem (sub_mem h_pow (one_mem B)) hu0

end IsSeriesGenerator

end New

end SeriesBounds
