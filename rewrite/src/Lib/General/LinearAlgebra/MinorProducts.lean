import Lib.DiscreteSeries.FlenstedJensen.Defs
import Lib.General.Analysis.HolomorphicIntegrals
import Lib.General.LinearAlgebra.HermitianMatrices

/-!
# Products of principal minors, Fischer, Hadamard, Cauchy–Binet

A principal minor is the signed volume of a parallelepiped projected onto a coordinate subspace.
`New.weightMinors w x` is the product of these volumes over the level sets `{i | t ≤ w i}`.
Model: finite products over integer levels, Schur complements, eigenvalues with `log λ ≤ λ - 1`,
and multilinear expansion over tuples of row indices.
-/

namespace New

open Matrix Finset Complex ComplexConjugate Norms.L2Operator DiscreteSeries

variable {n : Type} [Fintype n] [DecidableEq n]
  {w o : n → ℤ} {x b b' : Matrix n n ℂ} {p : n → Prop} {c : ℤ} {d : n → ℂ} [DecidablePred p]

/-! ### Level products -/

omit [DecidableEq n] in
theorem DiscreteSeries.neg_sum_abs_le_and_le_sum_abs (w : n → ℤ) (i : n) :
    -∑ j : n, |w j| ≤ w i ∧ w i ≤ ∑ j : n, |w j| := by
  have h : |w i| ≤ ∑ j : n, |w j| :=
    single_le_sum (f := fun j ↦ |w j|) (fun j _ ↦ abs_nonneg _) (mem_univ i)
  have h1 := le_abs_self (w i)
  have h2 := neg_abs_le (w i)
  constructor <;> omega

/-- Splitting a product over consecutive integers. -/
private lemma prod_Ioc_split (f : ℤ → ℂ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∏ t ∈ Ioc a c, f t = (∏ t ∈ Ioc a b, f t) * ∏ t ∈ Ioc b c, f t := by
  rw [← prod_union (Ioc_disjoint_Ioc_of_le le_rfl), Ioc_union_Ioc_eq_Ioc hab hbc]

theorem weightMinors_transpose : weightMinors w xᵀ = weightMinors w x := by
  refine finprod_congr fun t ↦ ?_
  rw [principalMinor_transpose, det_transpose]

lemma conj_weightMinors : conj (weightMinors w x) = weightMinors w xᴴ := by
  unfold weightMinors
  refine (conjAe.toMulEquiv.map_finprod _).trans (finprod_congr fun t ↦ ?_)
  change conj (principalMinor x (t ≤ w ·) / ite (t ≤ 0) x.det 1) = _
  rw [map_div₀, principalMinor_conjTranspose, det_conjTranspose]
  split_ifs <;> simp

/-- With levels bounded by `a ≤ w i ≤ b`, only finitely many factors matter. -/
theorem weightMinors_eq_det_zpow_mul_prod (hx : x.det ≠ 0) (a b : ℤ)
    (hw : ∀ i : n, a ≤ w i ∧ w i ≤ b) :
    weightMinors w x = x.det ^ a * ∏ t ∈ Ioc a b, principalMinor x (t ≤ w ·) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have h1 (t : ℤ) : principalMinor x (t ≤ w ·) = 1 :=
      principalMinor_of_forall_not fun i ↦ (hn.false i).elim
    have h2 : x.det = 1 := det_isEmpty
    simp [weightMinors, h1, h2]
  have hab : a ≤ b := (hw i₀).1.trans (hw i₀).2
  obtain ⟨a', ha', ha0⟩ : ∃ a' : ℤ, a' ≤ a ∧ a' ≤ 0 := ⟨min a 0, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨b', hb', hb0⟩ : ∃ b' : ℤ, b ≤ b' ∧ 0 ≤ b' := ⟨max b 0, le_max_left _ _, le_max_right _ _⟩
  have low (t : ℤ) (ht : t ≤ a) : principalMinor x (t ≤ w ·) = x.det :=
    principalMinor_of_forall fun i ↦ ht.trans (hw i).1
  have high (t : ℤ) (ht : b < t) : principalMinor x (t ≤ w ·) = 1 :=
    principalMinor_of_forall_not fun i h ↦ by have := (hw i).2; omega
  have h_supp : Function.mulSupport (fun t : ℤ ↦ principalMinor x (t ≤ w ·) / ite (t ≤ 0) x.det 1)
      ⊆ Ioc a' b' := by
    intro t ht
    rw [Function.mem_mulSupport] at ht
    rw [coe_Ioc, Set.mem_Ioc]
    by_contra h
    apply ht
    rcases lt_or_ge a' t with h1 | h1
    · have h2 : b' < t := by omega
      rw [high t (by omega), if_neg (by omega), div_one]
    · rw [low t (by omega), if_pos (by omega), div_self hx]
  have h_den : ∏ t ∈ Ioc a' b', ite (t ≤ 0) x.det 1 = x.det ^ (-a') := by
    have h_filter : (Ioc a' b').filter (· ≤ 0) = Ioc a' 0 := by
      ext t; simp only [mem_filter, mem_Ioc]; omega
    rw [← prod_filter, h_filter, prod_const, Int.card_Ioc, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega), zero_sub]
  have h_num : ∏ t ∈ Ioc a' b', principalMinor x (t ≤ w ·) =
      x.det ^ (a - a') * ∏ t ∈ Ioc a b, principalMinor x (t ≤ w ·) := by
    have h_first : ∏ t ∈ Ioc a' a, principalMinor x (t ≤ w ·) = x.det ^ (a - a') := by
      rw [prod_congr rfl fun t ht ↦ low t (mem_Ioc.1 ht).2, prod_const, Int.card_Ioc,
        ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    have h_last : ∏ t ∈ Ioc b b', principalMinor x (t ≤ w ·) = 1 :=
      prod_eq_one fun t ht ↦ high t (mem_Ioc.1 ht).1
    rw [prod_Ioc_split _ ha' (hab.trans hb'), prod_Ioc_split _ hab hb', h_first, h_last, mul_one]
  rw [weightMinors, finprod_eq_prod_of_mulSupport_subset _ h_supp, prod_div_distrib, h_num, h_den,
    show a - a' = a + -a' by ring, zpow_add₀ hx, mul_right_comm,
    mul_div_cancel_right₀ _ (zpow_ne_zero _ hx)]

/-- Reversing the weight: reflect the levels `t ↦ 1 - t` and use Jacobi on each complement. -/
theorem weightMinors_neg (hx : x.det ≠ 0) (w : n → ℤ) :
    weightMinors (-w) x = weightMinors w x⁻¹ := by
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℤ, 0 ≤ S ∧ ∀ i, -S ≤ w i ∧ w i ≤ S :=
    ⟨∑ j, |w j|, sum_nonneg fun _ _ ↦ abs_nonneg _, neg_sum_abs_le_and_le_sum_abs w⟩
  have hdet_inv : x⁻¹.det = x.det⁻¹ := by rw [det_nonsing_inv, Ring.inverse_eq_inv']
  have hx' : x⁻¹.det ≠ 0 := by rw [hdet_inv]; exact inv_ne_zero hx
  have hS' (i : n) : -S ≤ (-w) i ∧ (-w) i ≤ S := by
    have := hS i; simp only [Pi.neg_apply]; omega
  have h_factor (s : ℤ) : principalMinor x (1 - s ≤ (-w) ·) =
      principalMinor x⁻¹ (s ≤ w ·) * x.det := by
    rw [jacobi_complementary_minor hx, div_mul_cancel₀ _ hx]
    congr 1
    funext i
    simp only [Pi.neg_apply, eq_iff_iff]
    omega
  have h_reflect : ∏ t ∈ Ioc (-S) S, principalMinor x (t ≤ (-w) ·) =
      ∏ s ∈ Ioc (-S) S, principalMinor x (1 - s ≤ (-w) ·) := by
    refine prod_nbij' (1 - ·) (1 - ·) (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t _ ↦ ?_)
      (fun t _ ↦ ?_) (fun t _ ↦ ?_)
    · simp only [coe_Ioc, Set.mem_Ioc, mem_coe, mem_Ioc] at ht ⊢; omega
    · simp only [coe_Ioc, Set.mem_Ioc, mem_coe, mem_Ioc] at ht ⊢; omega
    · simp
    · simp
    · simp
  rw [weightMinors_eq_det_zpow_mul_prod hx (-S) S hS',
    weightMinors_eq_det_zpow_mul_prod hx' (-S) S hS, h_reflect,
    prod_congr rfl fun s _ ↦ h_factor s, prod_mul_distrib, prod_const, Int.card_Ioc,
    ← zpow_natCast x.det, Int.toNat_of_nonneg (by omega), hdet_inv, inv_zpow', neg_neg,
    mul_left_comm, ← zpow_add₀ hx, mul_comm, show -S + (S - -S) = S by ring]

/-- `det` of an analytic matrix family is analytic: the Leibniz sum. -/
private lemma analyticAt_det_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : Type*} [Fintype m] [DecidableEq m] {M : E → Matrix m m ℂ} {z : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y ↦ M y i j) z) : AnalyticAt ℂ (fun y ↦ (M y).det) z := by
  simp only [det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod _ fun i _ ↦ h (σ i) i

lemma analyticAt_weightMinors (hx : x.det ≠ 0) : AnalyticAt ℂ (weightMinors w) x := by
  have entry (i j : n) : AnalyticAt ℂ (fun y : Matrix n n ℂ ↦ y i j) x :=
    (LinearMap.toContinuousLinearMap (entryLinearMap ℂ ℂ i j)).analyticAt x
  set S : ℤ := ∑ j, |w j|
  have h_det : AnalyticAt ℂ (fun y : Matrix n n ℂ ↦ y.det) x :=
    analyticAt_det_of_entries (M := fun y ↦ y) entry
  have h_minor (t : ℤ) : AnalyticAt ℂ (fun y ↦ principalMinor y (t ≤ w ·)) x :=
    analyticAt_det_of_entries (M := fun y ↦ y.toSquareBlockProp (t ≤ w ·)) fun i j ↦ entry i j
  have h_formula : AnalyticAt ℂ
      (fun y ↦ y.det ^ (-S) * ∏ t ∈ Ioc (-S) S, principalMinor y (t ≤ w ·)) x :=
    (h_det.zpow hx).mul (Finset.analyticAt_fun_prod _ fun t _ ↦ h_minor t)
  refine h_formula.congr ?_
  filter_upwards [h_det.continuousAt.eventually_ne hx] with y hy
  exact (weightMinors_eq_det_zpow_mul_prod hy _ _ (neg_sum_abs_le_and_le_sum_abs w)).symm

@[simp]
theorem weightMinors_const (hx : x.det ≠ 0) (c : ℤ) :
    weightMinors (fun _ : n ↦ c) x = x.det ^ c := by
  rw [weightMinors_eq_det_zpow_mul_prod hx c c fun _ ↦ ⟨le_rfl, le_rfl⟩, Ioc_self, prod_empty,
    mul_one]

/-- Raising the top part `p` of the weight by one inserts exactly one level, equal to `p`. -/
private lemma weightMinors_add_one (hx : x.det ≠ 0) (w : n → ℤ)
    (h_top : ∀ i j : n, p i → ¬p j → w j ≤ w i) :
    weightMinors (fun i : n ↦ w i + (if p i then 1 else 0)) x =
      weightMinors w x * principalMinor x p := by
  by_cases hp : ∃ i, p i
  swap
  · have hp' : ∀ i, ¬p i := fun i hi ↦ hp ⟨i, hi⟩
    simp [hp', principalMinor_of_forall_not hp']
  obtain ⟨m, hm, h_min⟩ := exists_min_image (univ.filter p) w
    (by obtain ⟨i, hi⟩ := hp; exact ⟨i, by simpa using hi⟩)
  replace hm : p m := (mem_filter.1 hm).2
  replace h_min : ∀ i, p i → w m ≤ w i := fun i hi ↦ h_min i (by simpa using hi)
  obtain ⟨S, hS⟩ : ∃ S : ℤ, ∀ i, -S ≤ w i ∧ w i ≤ S :=
    ⟨_, neg_sum_abs_le_and_le_sum_abs w⟩
  set w' : n → ℤ := fun i ↦ w i + if p i then 1 else 0 with hw'
  have hS' (i : n) : -S ≤ w' i ∧ w' i ≤ S + 1 := by
    have := hS i; simp only [hw']; split_ifs <;> omega
  have below (t : ℤ) (ht : t ≤ w m) : principalMinor x (t ≤ w' ·) = principalMinor x (t ≤ w ·) := by
    congr 1
    funext i
    by_cases hi : p i
    · have := h_min i hi; simp only [hw', if_pos hi, eq_iff_iff]; omega
    · simp only [hw', if_neg hi, add_zero]
  have at_level : principalMinor x (w m + 1 ≤ w' ·) = principalMinor x p := by
    congr 1
    funext i
    by_cases hi : p i
    · have := h_min i hi; simp only [hw', if_pos hi, hi, eq_iff_iff, iff_true]; omega
    · have := h_top m i hm hi; simp only [hw', if_neg hi, hi, eq_iff_iff, iff_false]; omega
  have above (t : ℤ) (ht : w m < t) :
      principalMinor x (t + 1 ≤ w' ·) = principalMinor x (t ≤ w ·) := by
    congr 1
    funext i
    by_cases hi : p i
    · simp only [hw', if_pos hi, eq_iff_iff]; omega
    · have := h_top m i hm hi; simp only [hw', if_neg hi, eq_iff_iff]; omega
  have h_one : Ioc (w m) (w m + 1) = {w m + 1} := by
    ext t; simp only [mem_Ioc, mem_singleton]; omega
  have h_shift : ∏ t ∈ Ioc (w m + 1) (S + 1), principalMinor x (t ≤ w' ·) =
      ∏ t ∈ Ioc (w m) S, principalMinor x (t ≤ w ·) := by
    rw [← map_add_right_Ioc, prod_map]
    exact prod_congr rfl fun t ht ↦ above t (mem_Ioc.1 ht).1
  have hm1 := (hS m).1
  have hm2 := (hS m).2
  rw [weightMinors_eq_det_zpow_mul_prod hx (-S) (S + 1) hS',
    weightMinors_eq_det_zpow_mul_prod hx (-S) S hS,
    prod_Ioc_split (fun t ↦ principalMinor x (t ≤ w' ·)) hm1 (by omega : w m ≤ S + 1),
    prod_Ioc_split (fun t ↦ principalMinor x (t ≤ w' ·)) (by omega : w m ≤ w m + 1)
      (by omega : w m + 1 ≤ S + 1), h_one, prod_singleton, at_level, h_shift,
    prod_Ioc_split (fun t ↦ principalMinor x (t ≤ w ·)) hm1 hm2,
    prod_congr rfl fun t ht ↦ below t (mem_Ioc.1 ht).2]
  ring

theorem weightMinors_add_ite (hx : x.det ≠ 0) (hc : 0 ≤ c)
    (h_top : ∀ i j : n, p i → ¬p j → w j ≤ w i) :
    weightMinors (fun i : n ↦ w i + (if p i then c else 0)) x =
      weightMinors w x * principalMinor x p ^ c := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hc
  induction k with
  | zero => simp
  | succ k ih =>
    have h_step : (fun i : n ↦ w i + (if p i then ((k + 1 : ℕ) : ℤ) else 0)) =
        fun i ↦ (w i + (if p i then (k : ℤ) else 0)) + (if p i then 1 else 0) := by
      funext i; split_ifs <;> push_cast <;> ring
    rw [h_step, weightMinors_add_one hx _ fun i j hi hj ↦ ?_, ih (Int.natCast_nonneg k),
      zpow_natCast, zpow_natCast, pow_succ, mul_assoc]
    have := h_top i j hi hj
    simp only [if_pos hi, if_neg hj]
    omega

theorem DiscreteSeries.weightMinors_ite_eq_zpow (hx : x.det ≠ 0) (hc : 0 ≤ c) :
    weightMinors (fun i : n ↦ if p i then c else 0) x = principalMinor x p ^ c := by
  have h := weightMinors_add_ite (w := fun _ ↦ 0) (p := p) hx hc fun _ _ _ _ ↦ le_rfl
  simpa only [zero_add, weightMinors_const hx, zpow_zero, one_mul] using h

/-- A diagonal stretch multiplies each projected volume by the stretch factors of its axes. -/
@[simp]
lemma weightMinors_diagonal_mul (hx : x.det ≠ 0) (hd : ∀ i : n, d i ≠ 0) :
    weightMinors w (diagonal d * x) = (∏ i : n, d i ^ w i) * weightMinors w x := by
  obtain ⟨S, hS⟩ : ∃ S : ℤ, ∀ i, -S ≤ w i ∧ w i ≤ S :=
    ⟨_, neg_sum_abs_le_and_le_sum_abs w⟩
  have h_minor (t : ℤ) : principalMinor (diagonal d * x) (t ≤ w ·) =
      (∏ i, ite (t ≤ w i) (d i) 1) * principalMinor x (t ≤ w ·) := by
    have h_block : (diagonal d * x).toSquareBlockProp (t ≤ w ·) =
        diagonal (fun i : {i // t ≤ w i} ↦ d i) * x.toSquareBlockProp (t ≤ w ·) := by
      ext i j
      rw [diagonal_mul]
      exact diagonal_mul d x i.1 j.1
    have h_prod : ∏ i : {i // t ≤ w i}, d i = ∏ i, ite (t ≤ w i) (d i) 1 := by
      rw [← prod_filter]
      exact (prod_subtype (univ.filter fun i ↦ t ≤ w i) (by simp) d).symm
    rw [principalMinor, h_block, det_mul, det_diagonal, h_prod, principalMinor]
  have h_count (i : n) : d i ^ (-S) * ∏ t ∈ Ioc (-S) S, ite (t ≤ w i) (d i) 1 = d i ^ w i := by
    have h1 := (hS i).1
    have h2 := (hS i).2
    have h_filter : (Ioc (-S) S).filter (· ≤ w i) = Ioc (-S) (w i) := by
      ext t; simp only [mem_filter, mem_Ioc]; omega
    rw [← prod_filter, h_filter, prod_const, Int.card_Ioc, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega), ← zpow_add₀ (hd i)]
    congr 1
    ring
  have h_det : (diagonal d * x).det ≠ 0 := by
    rw [det_mul, det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ ↦ hd i) hx
  rw [weightMinors_eq_det_zpow_mul_prod h_det _ _ hS, weightMinors_eq_det_zpow_mul_prod hx _ _ hS,
    det_mul, det_diagonal, mul_zpow, prod_congr rfl fun t _ ↦ h_minor t, prod_mul_distrib,
    prod_comm, ← prod_zpow]
  simp_rw [← h_count, prod_mul_distrib]
  ring

@[simp]
theorem weightMinors_one : weightMinors w 1 = 1 := by
  refine finprod_eq_one_of_forall_eq_one fun t ↦ ?_
  simp

@[simp]
theorem weightMinors_diagonal (hd : ∀ i : n, d i ≠ 0) :
    weightMinors w (diagonal d) = ∏ i : n, d i ^ w i := by
  have h := weightMinors_diagonal_mul (w := w) (x := 1) (by simp) hd
  rwa [Matrix.mul_one, weightMinors_one, mul_one] at h

/-! ### Invertible triangular matrices -/

/-- Only the identity permutation survives in the Leibniz sum. -/
theorem DiscreteSeries.det_eq_prod_diag_of_blockTriangular (ho : o.Injective)
    (h_tri : b.BlockTriangular o) : b.det = ∏ i : n, b i i := by
  rw [det_apply', sum_eq_single (1 : Equiv.Perm n)]
  · simp
  · intro σ _ hσ
    rw [mul_eq_zero]
    refine Or.inr (by_contra fun h ↦ hσ ?_)
    have h_le (i : n) : o (σ i) ≤ o i := by
      by_contra hlt
      exact h (prod_eq_zero (mem_univ i) (h_tri (not_le.1 hlt)))
    have h_sum : ∑ i, o (σ i) = ∑ i, o i := Equiv.sum_comp σ o
    refine Equiv.ext fun i ↦ ho ?_
    exact (sum_eq_sum_iff_of_le fun i _ ↦ h_le i).1 h_sum i (mem_univ i)
  · simp

theorem IsBorelMatrix.mul (hb : IsBorelMatrix o b) (hb' : IsBorelMatrix o b') :
    IsBorelMatrix o (b * b') := by
  refine ⟨fun i j hij ↦ ?_, by rw [det_mul]; exact mul_ne_zero hb.2 hb'.2⟩
  rw [mul_apply]
  refine sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge (o k) (o i) with h | h
  · rw [hb.1 h, zero_mul]
  · rw [hb'.1 (hij.trans_le h), mul_zero]

/-- Left multiplication by `b` is an injective, hence surjective, linear map of the finite
dimensional space of triangular matrices; so the solution of `b X = 1` is triangular. -/
theorem IsBorelMatrix.inv (hb : IsBorelMatrix o b) : IsBorelMatrix o b⁻¹ := by
  have hu : IsUnit b.det := hb.2.isUnit
  let V : Submodule ℂ (Matrix n n ℂ) :=
    { carrier := {X | X.BlockTriangular o}
      add_mem' := fun hX hY ↦ hX.add hY
      zero_mem' := blockTriangular_zero
      smul_mem' := fun c X hX i j h ↦ by simp [hX h] }
  let L : V →ₗ[ℂ] V := (LinearMap.mulLeft ℂ b).restrict fun X hX ↦ BlockTriangular.mul hb.1 hX
  have h_inj : Function.Injective L := fun X Y h ↦ by
    have h' : b * X.1 = b * Y.1 := congrArg Subtype.val h
    have := congrArg (b⁻¹ * ·) h'
    exact Subtype.ext (by simpa [← Matrix.mul_assoc, nonsing_inv_mul _ hu] using this)
  obtain ⟨X, hX⟩ := (LinearMap.injective_iff_surjective.1 h_inj) ⟨1, blockTriangular_one⟩
  have h_one : b * X.1 = 1 := congrArg Subtype.val hX
  refine ⟨?_, ?_⟩
  · rw [inv_eq_right_inv h_one]
    exact X.2
  · rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hb.2

theorem IsBorelMatrix.diag_ne_zero (ho : o.Injective) (hb : IsBorelMatrix o b) (i : n) :
    b i i ≠ 0 := by
  intro h
  exact hb.2 ((det_eq_prod_diag_of_blockTriangular ho hb.1).trans (prod_eq_zero (mem_univ i) h))

theorem IsBorelMatrix.mul_apply_diag (ho : o.Injective) (hb : IsBorelMatrix o b)
    (hb' : IsBorelMatrix o b') (i : n) : (b * b') i i = b i i * b' i i := by
  rw [mul_apply, sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne (ho.ne hk) with h | h
    · rw [hb.1 h, zero_mul]
    · rw [hb'.1 h, mul_zero]
  · simp

theorem IsBorelMatrix.inv_apply_diag (ho : o.Injective) (hb : IsBorelMatrix o b) (i : n) :
    b⁻¹ i i = (b i i)⁻¹ := by
  have h := mul_apply_diag ho hb hb.inv i
  rw [mul_nonsing_inv _ hb.2.isUnit, one_apply_eq] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end New

/-! ## Fischer and Hadamard -/

section FischerInequality

open Matrix ComplexOrder Fin

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Fischer: the volume of a Gram parallelepiped is the volume of the first block of edges times the
volume of the projections of the others onto its orthogonal complement (the Schur complement),
and projecting cannot lengthen. -/
theorem New.fischer_det_inequality {m : Type*} [Fintype m] [DecidableEq m]
    {z : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  set A := z.toBlocks₁₁ with hAdef
  set B := z.toBlocks₁₂ with hBdef
  set D := z.toBlocks₂₂ with hDdef
  have h21 : z.toBlocks₂₁ = Bᴴ := by
    ext i j
    exact (hz.1.apply (Sum.inr i) (Sum.inl j)).symm
  have hz_eq : z = fromBlocks A B Bᴴ D := by rw [← h21, hAdef, hBdef, hDdef, fromBlocks_toBlocks]
  have hA : A.PosSemidef := hz.submatrix Sum.inl
  have hD : D.PosSemidef := hz.submatrix Sum.inr
  by_cases h_det : A.det = 0
  · obtain ⟨v, hv, hAv⟩ := exists_mulVec_eq_zero_iff.2 h_det
    set u : m ⊕ n → ℂ := Sum.elim v 0 with hu
    have h_form : star u ⬝ᵥ (z *ᵥ u) = 0 := by
      have h1 : ∀ i, (z *ᵥ u) (Sum.inl i) = (A *ᵥ v) i := fun i ↦ by
        simp [mulVec, dotProduct, Fintype.sum_sum_type, hu, hAdef, toBlocks₁₁]
      simp [dotProduct, Fintype.sum_sum_type, h1, hAv, hu]
    have hu0 : u ≠ 0 := fun h ↦ hv (funext fun i ↦ congrFun h (Sum.inl i))
    have h_zero : z.det = 0 :=
      exists_mulVec_eq_zero_iff.1 ⟨u, hu0, (hz.dotProduct_mulVec_zero_iff u).1 h_form⟩
    rw [h_zero, norm_zero]
    positivity
  have hApd : A.PosDef := hA.posDef_iff_det_ne_zero.2 h_det
  let _ : Invertible A := hApd.isUnit.invertible
  have hS : (D - Bᴴ * A⁻¹ * B).PosSemidef :=
    (PosDef.fromBlocks₁₁ B D hApd).1 (hz_eq ▸ hz)
  have h_det_z : z.det = A.det * (D - Bᴴ * A⁻¹ * B).det := by
    conv_lhs => rw [hz_eq]
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  rw [h_det_z, norm_mul]
  refine mul_le_mul_of_nonneg_left (norm_det_le_norm_det_of_posSemidef hS ?_) (norm_nonneg _)
  rw [sub_sub_cancel]
  exact hApd.inv.posSemidef.conjTranspose_mul_mul_same B

theorem New.fischer_inequality {z : Matrix n n ℂ} (hz : z.PosSemidef) (p q : n → Prop)
    {r : n → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h_disj : ∀ i : n, p i → ¬q i) (h_union : ∀ i : n, r i ↔ p i ∨ q i) :
    ‖principalMinor z r‖ ≤ ‖principalMinor z p‖ * ‖principalMinor z q‖ := by
  -- list the edges in `p` first and those in `q` second
  let f : {i // p i} ⊕ {i // q i} → {i // r i} :=
    Sum.elim (fun i ↦ ⟨i.1, (h_union _).2 (.inl i.2)⟩) fun i ↦ ⟨i.1, (h_union _).2 (.inr i.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) h <;>
        have h' : i = j := congrArg Subtype.val h
      · subst h'; rfl
      · subst h'; exact (h_disj i hi hj).elim
      · subst h'; exact (h_disj i hj hi).elim
      · subst h'; rfl
    · rintro ⟨i, hi⟩
      rcases (h_union i).1 hi with h | h
      · exact ⟨.inl ⟨i, h⟩, rfl⟩
      · exact ⟨.inr ⟨i, h⟩, rfl⟩
  let e := Equiv.ofBijective f hf
  have h_psd : ((z.toSquareBlockProp r).submatrix e e).PosSemidef :=
    (hz.submatrix Subtype.val).submatrix e
  rw [principalMinor, ← det_submatrix_equiv_self e]
  exact fischer_det_inequality h_psd

/-- Hadamard: after scaling every edge to length one the eigenvalues have sum `k`, and
`λ ≤ exp (λ - 1)` bounds their product by `1`. -/
lemma New.hadamard_det_inequality {k : ℕ} {z : Matrix (Fin k) (Fin k) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ∏ i : Fin k, ‖z i i‖ := by
  by_cases h0 : ∃ i, z i i = 0
  · obtain ⟨i, hi⟩ := h0
    have h_form : star (Pi.single i 1 : Fin k → ℂ) ⬝ᵥ (z *ᵥ Pi.single i 1) = 0 := by
      simp [mulVec_single_one, hi, ← Pi.single_star, single_dotProduct]
    have h_det : z.det = 0 := exists_mulVec_eq_zero_iff.1
      ⟨_, by simp, (hz.dotProduct_mulVec_zero_iff _).1 h_form⟩
    rw [h_det, norm_zero]
    positivity
  have h0' : ∀ i, z i i ≠ 0 := fun i hi ↦ h0 ⟨i, hi⟩
  have h_re (i : Fin k) : z i i = ((z i i).re : ℂ) ∧ 0 < (z i i).re := by
    obtain ⟨hr, hi⟩ := Complex.nonneg_iff.1 (hz.diag_nonneg (i := i))
    have heq : z i i = ((z i i).re : ℂ) := Complex.ext rfl (by simp [← hi])
    exact ⟨heq, lt_of_le_of_ne hr fun h ↦ h0' i (by rw [heq, ← h, Complex.ofReal_zero])⟩
  set s : Fin k → ℂ := fun i ↦ ((Real.sqrt (z i i).re)⁻¹ : ℝ) with hs
  set C := diagonal s * z * diagonal s with hC
  have hsH : (diagonal s)ᴴ = diagonal s := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp [hs]
  have hCpsd : C.PosSemidef := by
    have := hz.conjTranspose_mul_mul_same (diagonal s)
    rwa [hsH] at this
  have h_sq (i : Fin k) : s i * s i * z i i = 1 := by
    have hpos := (h_re i).2
    have hr : (Real.sqrt (z i i).re)⁻¹ * (Real.sqrt (z i i).re)⁻¹ * (z i i).re = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    rw [(h_re i).1]
    simp only [hs, ← (h_re i).1]
    rw [(h_re i).1]
    simp only [Complex.ofReal_re]
    exact_mod_cast hr
  have h_diag (i : Fin k) : C i i = 1 := by
    rw [hC, mul_diagonal, diagonal_mul, ← h_sq i]
    ring
  have h_trace : ∑ i, hCpsd.1.eigenvalues i = k := by
    have h := hCpsd.1.trace_eq_sum_eigenvalues
    simp only [trace, diag_apply, h_diag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h
    have h' := congrArg Complex.re h
    simpa using h'.symm
  have h_C : ‖C.det‖ ≤ 1 := by
    rw [hCpsd.1.det_eq_prod_eigenvalues, norm_prod]
    calc ∏ i, ‖((hCpsd.1.eigenvalues i : ℝ) : ℂ)‖
        ≤ ∏ i, Real.exp (hCpsd.1.eigenvalues i - 1) := by
          refine prod_le_prod (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
          rw [Complex.norm_of_nonneg (hCpsd.eigenvalues_nonneg i)]
          simpa using Real.add_one_le_exp (hCpsd.1.eigenvalues i - 1)
      _ = 1 := by
          rw [← Real.exp_sum, sum_sub_distrib, h_trace]
          simp
  have h_back : z.det = C.det * ∏ i, z i i := by
    have h_one : (∏ i, s i) * (∏ i, s i) * ∏ i, z i i = 1 := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_eq_one fun i _ ↦ h_sq i
    rw [hC, det_mul, det_mul, det_diagonal]
    linear_combination (-z.det) * h_one
  rw [h_back, norm_mul, norm_prod]
  exact mul_le_of_le_one_left (by positivity) h_C

end FischerInequality

/-! ## Expansions in minors -/

section MinorExpansions

open Matrix Finset Set.powersetCard ComplexOrder

namespace New

variable {R I L N c : Type} [CommRing R] {k : ℕ}

/-- The elements of a set of `k` indices in increasing order. -/
abbrev enumSubset [LinearOrder I] (S : Set.powersetCard I k) : Fin k → I := ofFinEmbEquiv.symm S

/-- Expand every column in the coordinate basis; a tuple of rows with a repeat spans no volume, and
the others are an increasing tuple followed by a permutation. -/
lemma alternatingMap_eq_sum_minors [Fintype I] [LinearOrder I]
    (f : (I → R) [⋀^Fin k]→ₗ[R] R) (X : Matrix I (Fin k) R) :
    f (fun a : Fin k ↦ X.col a) = ∑ S : Set.powersetCard I k,
      (X.submatrix (enumSubset S) id).det * f fun a : Fin k ↦ Pi.single (enumSubset S a) 1 := by
  classical
  set F : (Fin k → I) → R := fun g ↦ (∏ a, X (g a) a) * f (fun a ↦ Pi.single (g a) 1) with hF
  have h_col : (fun a : Fin k ↦ X.col a) = fun a ↦ ∑ i : I, X i a • Pi.single i (1 : R) := by
    funext a j
    simp [Finset.sum_apply, Pi.single_apply]
  have h_expand : f (fun a ↦ X.col a) = ∑ g : Fin k → I, F g := by
    rw [h_col, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  have h_inj : ∑ g ∈ univ.filter (fun g : Fin k → I ↦ Function.Injective g), F g = ∑ g, F g := by
    refine sum_filter_of_ne fun g _ hg ↦ by_contra fun h ↦ hg ?_
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.1 h
    simp only [hF]
    rw [f.map_eq_zero_of_eq _ (i := a) (j := b) (by rw [hab]) hne, mul_zero]
  have h_range (S : Set.powersetCard I k) (y : I) : y ∈ Set.range (enumSubset S) ↔ y ∈ S :=
    mem_range_ofFinEmbEquiv_symm_iff_mem S y
  have h_enum (S : Set.powersetCard I k) : Function.Injective (enumSubset S) :=
    (ofFinEmbEquiv.symm S).injective
  have h_sort : ∑ q : Set.powersetCard I k × Equiv.Perm (Fin k), F (enumSubset q.1 ∘ q.2) =
      ∑ g ∈ univ.filter (fun g : Fin k → I ↦ Function.Injective g), F g := by
    refine sum_bij (fun q _ ↦ enumSubset q.1 ∘ q.2) (fun q _ ↦ ?_) (fun q _ q' _ h ↦ ?_)
      (fun g hg ↦ ?_) (fun _ _ ↦ rfl)
    · simpa using (h_enum q.1).comp q.2.injective
    · have h1 : q.1 = q'.1 := by
        refine SetLike.ext fun y ↦ ?_
        rw [← h_range, ← h_range, ← q.2.surjective.range_comp, ← q'.2.surjective.range_comp, h]
      obtain ⟨S, σ⟩ := q
      obtain ⟨S', σ'⟩ := q'
      dsimp only at h1 h
      subst h1
      exact Prod.ext rfl (Equiv.ext fun a ↦ h_enum S (congrFun h a))
    · have hg' : Function.Injective g := (mem_filter.1 hg).2
      let S : Set.powersetCard I k := ⟨univ.image g,
        Set.powersetCard.mem_iff.2 (by simp [card_image_of_injective _ hg'])⟩
      have h_mem (a : Fin k) : g a ∈ Set.range (enumSubset S) :=
        (h_range S _).2 (show g a ∈ univ.image g from mem_image_of_mem g (mem_univ a))
      choose σ hσ using h_mem
      have hσ_inj : Function.Injective σ := fun a b h ↦ hg' (by rw [← hσ a, ← hσ b, h])
      exact ⟨(S, Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ_inj)), mem_univ _,
        funext hσ⟩
  rw [h_expand, ← h_inj, ← h_sort, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [det_apply, sum_mul]
  refine sum_congr rfl fun σ _ ↦ ?_
  have h_perm : f (fun a ↦ Pi.single (enumSubset S (σ a)) 1) =
      Equiv.Perm.sign σ • f (fun a ↦ Pi.single (enumSubset S a) 1) :=
    f.map_perm (fun a ↦ Pi.single (enumSubset S a) 1) σ
  simp only [hF, Function.comp_apply, h_perm, submatrix_apply, id_eq, smul_mul_assoc,
    mul_smul_comm]

/-- Cauchy–Binet. -/
theorem det_mul_eq_sum_minors [Fintype I] [LinearOrder I] (A : Matrix (Fin k) I R)
    (X : Matrix I (Fin k) R) :
    (A * X).det = ∑ S : Set.powersetCard I k,
      (X.submatrix (enumSubset S) id).det * (A.submatrix id (enumSubset S)).det := by
  -- the signed volume of the images under `A` of `k` vectors
  let f : (I → R) [⋀^Fin k]→ₗ[R] R := detRowAlternating.compLinearMap A.mulVecLin
  have h_value (v : Fin k → I → R) : f v = (Matrix.of fun j a ↦ (A *ᵥ v a) j).det :=
    (det_transpose (Matrix.of fun j a ↦ (A *ᵥ v a) j)).symm ▸ rfl
  have h_all : f (fun a ↦ X.col a) = (A * X).det := by
    rw [h_value]; rfl
  have h_basis (S : Set.powersetCard I k) :
      f (fun a ↦ Pi.single (enumSubset S a) 1) = (A.submatrix id (enumSubset S)).det := by
    rw [h_value]
    congr 1
    ext j a
    simp [mulVec_single_one]
  rw [← h_all, alternatingMap_eq_sum_minors]
  exact sum_congr rfl fun S _ ↦ by rw [h_basis]

/-- The determinant of `(Y Z)` is alternating and multilinear in the columns of `Y`. -/
lemma exists_alternatingMap_det_fromCols [Fintype L] [DecidableEq L] (e : L ≃ Fin k ⊕ c)
    (Z : Matrix L c R) :
    ∃ f : (L → R) [⋀^Fin k]→ₗ[R] R, ∀ Y : Matrix L (Fin k) R,
      ((fromCols Y Z).submatrix id e).det = f fun a : Fin k ↦ Y.col a := by
  classical
  let M : (Fin k → L → R) → Matrix L L R := fun v ↦
    (fromCols (Matrix.of fun x a ↦ v a x) Z).submatrix id e
  have h_update (v : Fin k → L → R) (a : Fin k) (u : L → R) :
      M (Function.update v a u) = (M v).updateCol (e.symm (.inl a)) u := by
    ext x y
    obtain ⟨y, rfl⟩ := e.symm.surjective y
    rcases y with b | b
    · rcases eq_or_ne b a with rfl | h
      · simp [M, updateCol_apply]
      · simp [M, updateCol_apply, h, Function.update_of_ne h]
    · simp [M, updateCol_apply]
  refine ⟨{ toFun := fun v ↦ (M v).det
            map_update_add' := fun v a u u' ↦ ?_
            map_update_smul' := fun v a t u ↦ ?_
            map_eq_zero_of_eq' := fun v a b hab hne ↦ ?_ }, fun Y ↦ rfl⟩
  · convert det_updateCol_add (M v) (e.symm (.inl a)) u u' using 2 <;> rw [← h_update] <;> congr!
  · rw [smul_eq_mul]
    convert det_updateCol_smul (M v) (e.symm (.inl a)) t u using 2
    · rw [← h_update]; congr!
    · congr 1; rw [← h_update]; congr!
  · refine det_zero_of_column_eq (i := e.symm (.inl a)) (j := e.symm (.inl b)) (by simpa) fun x ↦ ?_
    simp [M, hab]

/-- Laplace expansion along a block of columns that are combinations of unit columns. -/
theorem det_fromCols_eq_sum_minors [Fintype L] [DecidableEq L] [Fintype N] [LinearOrder N]
    (e : L ≃ Fin k ⊕ c) (r : N → L) (X : Matrix N (Fin k) R) (Z : Matrix L c R) :
    ((fromCols ((1 : Matrix L L R).submatrix id r * X) Z).submatrix id e).det =
      ∑ S : Set.powersetCard N k, (X.submatrix (enumSubset S) id).det *
        ((fromCols ((1 : Matrix L L R).submatrix id (r ∘ enumSubset S)) Z).submatrix id e).det := by
  obtain ⟨f, hf⟩ := exists_alternatingMap_det_fromCols e Z
  set M : Matrix L N R := (1 : Matrix L L R).submatrix id r with hM
  have h_unit (S : Set.powersetCard N k) :
      (f.compLinearMap M.mulVecLin) (fun a ↦ Pi.single (enumSubset S a) 1) =
        ((fromCols ((1 : Matrix L L R).submatrix id (r ∘ enumSubset S)) Z).submatrix id e).det := by
    rw [hf]
    refine congrArg f (funext fun a ↦ ?_)
    exact (mulVec_single_one M (enumSubset S a)).trans rfl
  have h_left : ((fromCols (M * X) Z).submatrix id e).det =
      (f.compLinearMap M.mulVecLin) (fun a ↦ X.col a) := by
    rw [hf]
    rfl
  rw [h_left, alternatingMap_eq_sum_minors]
  exact sum_congr rfl fun S _ ↦ by rw [h_unit]

/-- Unit columns at `ι` leave the volume spanned by the other coordinates `t`. -/
lemma norm_det_fromCols_one_submatrix [Fintype L] [DecidableEq L] [Fintype c] [DecidableEq c]
    (e : L ≃ Fin k ⊕ c) {ι : Fin k → L} {t : c → L} (h_bij : Function.Bijective (Sum.elim ι t))
    (Z : Matrix L c ℂ) :
    ‖((fromCols ((1 : Matrix L L ℂ).submatrix id ι) Z).submatrix id e).det‖ =
      ‖(Z.submatrix t id).det‖ := by
  let ε : Fin k ⊕ c ≃ L := Equiv.ofBijective _ h_bij
  set M := (fromCols ((1 : Matrix L L ℂ).submatrix id ι) Z).submatrix id e with hM
  -- list rows in the order `ι, t` and columns as in `e`
  have h_block : M.submatrix (e.symm.trans ε) id =
      (fromBlocks 1 (Z.submatrix ι id) 0 (Z.submatrix t id)).submatrix e e := by
    ext x y
    obtain ⟨x, rfl⟩ := e.symm.surjective x
    obtain ⟨y, rfl⟩ := e.symm.surjective y
    simp only [hM, submatrix_apply, id_eq, Equiv.trans_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]
    rcases x with a | a <;> rcases y with b | b
    · simp [ε, one_apply, (h_bij.1.comp Sum.inl_injective).eq_iff]
      exact if_congr ⟨fun h ↦ Sum.inl_injective (h_bij.1 (a₁ := .inl a) (a₂ := .inl b) h),
        fun h ↦ h ▸ rfl⟩ rfl rfl
    · rfl
    · have h_ne : t a ≠ ι b := fun h ↦ Sum.inr_ne_inl (h_bij.1 (a₁ := .inr a) (a₂ := .inl b) h)
      simp [ε, h_ne]
    · rfl
  have h_det := congrArg (fun A ↦ ‖A.det‖) h_block
  simpa [det_permute, det_fromBlocks_zero₂₁, abs_unit_intCast] using h_det

/-- Cauchy–Binet makes the sum of all squared minors a Gram determinant; Hadamard bounds it. -/
theorem sum_norm_det_fromCols_sq_le [Fintype L] [DecidableEq L] [Fintype c] [Fintype N]
    [LinearOrder N] (e : L ≃ Fin k ⊕ c) (r : N ↪ L) (Z : Matrix L c ℂ) :
    ∑ S : Set.powersetCard N k,
        ‖((fromCols ((1 : Matrix L L ℂ).submatrix id (r ∘ enumSubset S)) Z).submatrix
          id e).det‖ ^ 2 ≤
      ∏ b : c, ∑ x : L, ‖Z x b‖ ^ 2 := by
  classical
  let _ : LinearOrder L := .lift' (Fintype.equivFin L) (Equiv.injective _)
  let ε : c ≃ Fin (Fintype.card c) := Fintype.equivFin c
  set Z' := Z.submatrix id ε.symm with hZ'
  set V : Set.powersetCard L (Fintype.card c) → ℝ :=
    fun U ↦ ‖(Z'.submatrix (enumSubset U) id).det‖ ^ 2 with hV
  have h_card : Fintype.card L = k + Fintype.card c := by simp [Fintype.card_congr e]
  have h_img (S : Set.powersetCard N k) :
      (univ.image (r ∘ enumSubset S))ᶜ.card = Fintype.card c := by
    have hinj : Function.Injective (r ∘ enumSubset S) :=
      r.injective.comp (ofFinEmbEquiv.symm S).injective
    rw [card_compl, card_image_of_injective _ hinj, card_univ, Fintype.card_fin, h_card,
      Nat.add_sub_cancel_left]
  let T (S : Set.powersetCard N k) : Set.powersetCard L (Fintype.card c) :=
    ⟨(univ.image (r ∘ enumSubset S))ᶜ, Set.powersetCard.mem_iff.2 (h_img S)⟩
  have h_memT (S : Set.powersetCard N k) (x : L) :
      x ∈ Set.range (enumSubset (T S)) ↔ x ∉ Set.range (r ∘ enumSubset S) := by
    rw [show (x ∈ Set.range (enumSubset (T S))) = (x ∈ T S) from
      propext (mem_range_ofFinEmbEquiv_symm_iff_mem (T S) x)]
    change x ∈ (univ.image (r ∘ enumSubset S))ᶜ ↔ _
    simp [Set.mem_range]
  have h_range (S : Set.powersetCard N k) (y : N) : y ∈ Set.range (enumSubset S) ↔ y ∈ S :=
    mem_range_ofFinEmbEquiv_symm_iff_mem S y
  have T_inj : Function.Injective T := by
    intro S S' h
    have h_im : univ.image (r ∘ enumSubset S) = univ.image (r ∘ enumSubset S') :=
      compl_injective (congrArg Subtype.val h)
    have h_ran : Set.range (enumSubset S) = Set.range (enumSubset S') := by
      have := congrArg (fun s : Finset L ↦ (s : Set L)) h_im
      simp only [coe_image, coe_univ, Set.image_univ, Set.range_comp] at this
      exact (Set.image_injective.2 r.injective) this
    exact SetLike.ext fun y ↦ by rw [← h_range, ← h_range, h_ran]
  have h_bij (S : Set.powersetCard N k) :
      Function.Bijective (Sum.elim (r ∘ enumSubset S) (enumSubset (T S) ∘ ε)) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨fun x ↦ ?_, by simp [h_card]⟩
    by_cases hx : x ∈ Set.range (r ∘ enumSubset S)
    · obtain ⟨a, ha⟩ := hx
      exact ⟨.inl a, ha⟩
    · obtain ⟨b, hb⟩ := (h_memT S x).2 hx
      exact ⟨.inr (ε.symm b), by simpa using hb⟩
  have h_term (S : Set.powersetCard N k) :
      ‖((fromCols ((1 : Matrix L L ℂ).submatrix id (r ∘ enumSubset S)) Z).submatrix
        id e).det‖ ^ 2 = V (T S) := by
    rw [norm_det_fromCols_one_submatrix e (h_bij S) Z, hV]
    dsimp only
    rw [← det_submatrix_equiv_self ε]
    congr 3
    ext a b
    simp [hZ']
  have h_gram : ∑ U, V U = ‖(Z'ᴴ * Z').det‖ := by
    have h_cb : (Z'ᴴ * Z').det = ((∑ U, V U : ℝ) : ℂ) := by
      rw [det_mul_eq_sum_minors, Complex.ofReal_sum]
      refine sum_congr rfl fun U _ ↦ ?_
      rw [← conjTranspose_submatrix, det_conjTranspose, hV]
      push_cast
      exact Complex.mul_conj' _
    rw [h_cb, Complex.norm_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have h_col (b : Fin (Fintype.card c)) : ‖(Z'ᴴ * Z') b b‖ = ∑ x, ‖Z x (ε.symm b)‖ ^ 2 := by
    have : (Z'ᴴ * Z') b b = ((∑ x, ‖Z x (ε.symm b)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_apply, Complex.ofReal_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      push_cast
      exact Complex.conj_mul' _
    rw [this, Complex.norm_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc _ = ∑ U ∈ univ.image T, V U := by
        rw [sum_image T_inj.injOn]
        exact sum_congr rfl fun S _ ↦ h_term S
    _ ≤ ∑ U, V U := sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = ‖(Z'ᴴ * Z').det‖ := h_gram
    _ ≤ ∏ b, ‖(Z'ᴴ * Z') b b‖ := hadamard_det_inequality (posSemidef_conjTranspose_mul_self Z')
    _ = ∏ b : c, ∑ x : L, ‖Z x b‖ ^ 2 := by
        rw [prod_congr rfl fun b _ ↦ h_col b]
        exact Equiv.prod_comp ε.symm fun b ↦ ∑ x : L, ‖Z x b‖ ^ 2

end New

end MinorExpansions
