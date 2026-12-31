import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# Gauss valuations and Newton polygons over the integral elements of ℚ̄_ℓ

Model: a polynomial `∑ yᵢ Y ^ i` is the set of plane points `(i, v(yᵢ))`. Its Gauss valuation of
radius `ρ` is the lowest height `v(yᵢ) + ρ i` of these points measured along lines of slope `-ρ`.
Additivity on products comes from the leftmost lowest points of the two factors, and the slopes
record the valuations of the roots.
-/

noncomputable section

namespace New.Selmer

open Polynomial Finset IsLocalRing

open scoped NNReal ENNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ] {ι : Type*} {ρ ρ' : ℚ≥0}

/-! ### The valuation on integral elements -/

lemma norm_coe_le_one (x : intQpBar ℓ) : ‖x.1‖ ≤ 1 := x.2

lemma ellVal_eq_top_iff {x : PadicAlgCl ℓ} : ellVal x = ⊤ ↔ x = 0 := by
  simp [ellVal]

lemma ellVal_zero : ellVal (0 : PadicAlgCl ℓ) = ⊤ := ellVal_eq_top_iff.2 rfl

lemma ellVal_congr_norm {x y : PadicAlgCl ℓ} (h_norm : ‖x‖ = ‖y‖) : ellVal x = ellVal y :=
  le_antisymm (ellVal_le_ellVal h_norm.ge) (ellVal_le_ellVal h_norm.le)

lemma ellVal_val_mul (x y : intQpBar ℓ) : ellVal (x * y).1 = ellVal x.1 + ellVal y.1 := by
  by_cases hx : x.1 = 0
  · rw [show (x * y).1 = x.1 * y.1 from rfl, hx, zero_mul, ellVal_zero, top_add]
  by_cases hy : y.1 = 0
  · rw [show (x * y).1 = x.1 * y.1 from rfl, hy, mul_zero, ellVal_zero, add_top]
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  have h_nonneg (z : intQpBar ℓ) : 0 ≤ -Real.logb ℓ ‖z.1‖ :=
    neg_nonneg.2 (Real.logb_nonpos hℓ (norm_nonneg _) (norm_coe_le_one z))
  rw [show (x * y).1 = x.1 * y.1 from rfl, ellVal_of_ne_zero (mul_ne_zero hx hy),
    ellVal_of_ne_zero hx, ellVal_of_ne_zero hy, norm_mul,
    Real.logb_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy), neg_add,
    ENNReal.ofReal_add (h_nonneg x) (h_nonneg y)]

lemma min_ellVal_le_ellVal_add (x y : intQpBar ℓ) :
    min (ellVal x.1) (ellVal y.1) ≤ ellVal (x + y).1 := by
  have h : ‖x.1 + y.1‖ ≤ max ‖x.1‖ ‖y.1‖ := IsUltrametricDist.norm_add_le_max _ _
  rcases le_max_iff.1 h with h | h
  · exact min_le_of_left_le (ellVal_le_ellVal h)
  · exact min_le_of_right_le (ellVal_le_ellVal h)

/-- `v = ellVal` as an additive valuation on `ℤ̄_ℓ = intQpBar ℓ`. -/
def ellAddVal : AddValuation (intQpBar ℓ) ℝ≥0∞ :=
  .of (fun x : intQpBar ℓ ↦ ellVal x.1) ellVal_zero (by simp [ellVal]) min_ellVal_le_ellVal_add
    ellVal_val_mul

lemma ellAddVal_apply (x : intQpBar ℓ) : ellAddVal x = ellVal x.1 := rfl

lemma ellVal_neg (x : intQpBar ℓ) : ellVal (-x).1 = ellVal x.1 := ellVal_congr_norm (norm_neg x.1)

lemma min_ellVal_le_ellVal_sub (x y : intQpBar ℓ) :
    min (ellVal x.1) (ellVal y.1) ≤ ellVal (x - y).1 := by
  simpa only [ellAddVal_apply] using ellAddVal.map_sub x y

lemma ellVal_add_eq_min_of_ne {x y : intQpBar ℓ} (h_ne : ellVal x.1 ≠ ellVal y.1) :
    ellVal (x + y).1 = min (ellVal x.1) (ellVal y.1) := by
  simpa only [ellAddVal_apply] using ellAddVal.map_add_of_distinct_val h_ne

lemma ellVal_sub_eq_min_of_ne {x y : intQpBar ℓ} (h_ne : ellVal x.1 ≠ ellVal y.1) :
    ellVal (x - y).1 = min (ellVal x.1) (ellVal y.1) := by
  rw [sub_eq_add_neg, ellVal_add_eq_min_of_ne (by rwa [ellVal_neg]), ellVal_neg]

lemma le_ellVal_sum {s : Finset ι} {f : ι → intQpBar ℓ} {c : ℝ≥0∞}
    (h_le : ∀ i ∈ s, c ≤ ellVal (f i).1) : c ≤ ellVal (∑ i ∈ s, f i).1 := by
  simpa only [ellAddVal_apply] using ellAddVal.map_le_sum (f := f) h_le

/-- The same bound after adding a height `d`. -/
lemma le_ellVal_sum_add {s : Finset ι} {f : ι → intQpBar ℓ} {c d : ℝ≥0∞}
    (h_le : ∀ i ∈ s, c ≤ ellVal (f i).1 + d) : c ≤ ellVal (∑ i ∈ s, f i).1 + d := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rw [sum_empty, show ((0 : intQpBar ℓ)).1 = 0 from rfl, ellVal_zero, top_add]; exact le_top
  obtain ⟨k, hk, h_min⟩ := s.exists_min_image (fun i ↦ ellVal (f i).1) hs
  refine (h_le k hk).trans ?_
  gcongr
  exact le_ellVal_sum h_min

lemma ellVal_eq_zero_iff_isUnit {x : intQpBar ℓ} : ellVal x.1 = 0 ↔ IsUnit x := by
  rw [isUnit_iff_dvd_one, dvd_iff_ellVal_le, ← ellAddVal_apply 1, AddValuation.map_one,
    nonpos_iff_eq_zero]

lemma ellVal_multiset_prod (s : Multiset (intQpBar ℓ)) :
    ellVal s.prod.1 = (s.map fun x : intQpBar ℓ ↦ ellVal x.1).sum := by
  induction s using Multiset.induction_on with
  | empty => exact ellVal_eq_zero_iff_isUnit.2 isUnit_one
  | cons x s ih =>
    rw [Multiset.prod_cons, ellVal_val_mul, ih, Multiset.map_cons, Multiset.sum_cons]

lemma ellVal_prod (s : Finset ι) (f : ι → intQpBar ℓ) :
    ellVal (∏ i ∈ s, f i).1 = ∑ i ∈ s, ellVal (f i).1 := by
  simpa using ellVal_multiset_prod (s.val.map f)

/-! ### Roots of monic polynomials -/

/-- Cauchy's bound: a root of size `> 1` would make the leading term of a monic integral polynomial
strictly larger than all the others. So the polynomial is a product of integral linear factors. -/
lemma splits_of_monic {g : (intQpBar ℓ)[X]} (hg : g.Monic) : g.Splits := by
  set Q : (PadicAlgCl ℓ)[X] := g.map (intQpBar ℓ).subtype with hQ_def
  have hQ : Q.Monic := hg.map _
  have h_bound (α : PadicAlgCl ℓ) (hα : α ∈ Q.roots) : ‖α‖ ≤ 1 := by
    by_contra h
    have h1 : 1 < ‖α‖ := lt_of_not_ge h
    have hx : Q.eval α = 0 := isRoot_of_mem_roots hα
    rw [eval_eq_sum_range, sum_range_succ, hQ.coeff_natDegree, one_mul] at hx
    have hd : 0 < Q.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
    have h_low : ‖∑ i ∈ range Q.natDegree, Q.coeff i * α ^ i‖ ≤ ‖α‖ ^ (Q.natDegree - 1) := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
      have hi' := mem_range.1 hi
      have h_coeff : ‖Q.coeff i‖ ≤ 1 := by
        rw [hQ_def, coeff_map]; exact norm_coe_le_one (g.coeff i)
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (by positivity) h_coeff).trans
        (pow_le_pow_right₀ h1.le (by omega))
    rw [eq_neg_of_add_eq_zero_right hx, norm_neg, norm_pow] at h_low
    exact absurd h_low (not_le.2 (pow_lt_pow_right₀ h1 (by omega)))
  have h_eq : g = (Q.roots.attach.map fun a ↦
      X - C (⟨a.1, h_bound _ a.2⟩ : intQpBar ℓ)).prod := by
    refine Polynomial.map_injective (intQpBar ℓ).subtype Subtype.val_injective ?_
    rw [Polynomial.map_multiset_prod, ← hQ_def, Multiset.map_map]
    conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ]
    rw [← Multiset.attach_map_val' Q.roots fun a ↦ X - C a]
    congr 1
    refine Multiset.map_congr rfl fun a _ ↦ ?_
    simp
  rw [h_eq]
  refine Splits.multisetProd fun f hf ↦ ?_
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hf
  exact Splits.X_sub_C _

lemma exists_eval_eq_zero_of_monic {g : (intQpBar ℓ)[X]} (hg : g.Monic) (h_deg : g.degree ≠ 0) :
    ∃ α : intQpBar ℓ, g.eval α = 0 :=
  (splits_of_monic hg).exists_eval_eq_zero h_deg

/-- Every rational `ρ ≥ 0` is a valuation: take a `den`-th root of `ℓ ^ num`. -/
lemma exists_ellVal_eq (ρ : ℚ≥0) : ∃ π : intQpBar ℓ, ellVal π.1 = (ρ : ℝ≥0) := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((ℓ : PadicAlgCl ℓ) ^ ρ.num) ρ.den_pos
  have hz_le : ‖z‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg z) ρ.den_ne_zero).1 (by
    rw [← norm_pow, hz, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_p_lt_one (p := ℓ)).le)
  have h_val : (ρ.den : ℝ≥0∞) * ellVal z = ρ.num := by
    rw [← ellVal_pow, hz, ellVal_pow, ellVal_ell, mul_one]
  have h_den : (ρ.den : ℝ≥0∞) * (ρ : ℝ≥0) = ρ.num :=
    mod_cast congrArg (NNRat.cast : ℚ≥0 → ℝ≥0) ρ.den_mul_eq_num
  exact ⟨⟨z, hz_le⟩, (ENNReal.mul_right_inj (by simp) (by simp)).1 (h_val.trans h_den.symm)⟩

instance isAlgClosed_residueField : IsAlgClosed (ResidueField (intQpBar ℓ)) := by
  refine .of_exists_root _ fun f hf h_irred ↦ ?_
  obtain ⟨g, rfl, h_deg, hg⟩ :=
    lifts_and_degree_eq_and_monic (mem_lifts_of_surjective residue_surjective f) hf
  obtain ⟨α, hα⟩ := exists_eval_eq_zero_of_monic hg
    (h_deg.trans_ne (degree_pos_of_irreducible h_irred).ne')
  exact ⟨residue _ α, by rw [eval_map_apply, hα, map_zero]⟩

/-! ### The Gauss valuation: lowest point of the Newton diagram -/

/-- The Gauss valuation of radius `ρ`: the least of the heights `v(yᵢ) + ρ i`. -/
def gaussVal (ρ : ℚ≥0) (g : (intQpBar ℓ)[X]) : ℝ≥0∞ :=
  ⨅ i : ℕ, ellVal (g.coeff i).1 + (ρ : ℝ≥0) * (i : ℝ≥0∞)

lemma gaussVal_le_coeff (g : (intQpBar ℓ)[X]) (i : ℕ) :
    gaussVal ρ g ≤ ellVal (g.coeff i).1 + (ρ : ℝ≥0) * (i : ℝ≥0∞) :=
  iInf_le _ i

lemma gaussVal_mono (h_le : ρ ≤ ρ') (g : (intQpBar ℓ)[X]) : gaussVal ρ g ≤ gaussVal ρ' g :=
  iInf_mono fun i ↦ by gcongr

lemma gaussVal_zero_poly : gaussVal ρ (0 : (intQpBar ℓ)[X]) = ⊤ := by
  simp [gaussVal, ellVal_zero]

lemma gaussVal_le_eval (g : (intQpBar ℓ)[X]) {y : intQpBar ℓ} (hy : (ρ : ℝ≥0) ≤ ellVal y.1) :
    gaussVal ρ g ≤ ellVal (g.eval y).1 := by
  rw [eval_eq_sum, sum_def]
  refine le_ellVal_sum fun i _ ↦ (gaussVal_le_coeff g i).trans ?_
  rw [ellVal_val_mul, SubmonoidClass.coe_pow, ellVal_pow, mul_comm (i : ℝ≥0∞)]
  gcongr

lemma gaussVal_le_eval_zero (g : (intQpBar ℓ)[X]) : gaussVal ρ g ≤ ellVal (g.eval 0).1 :=
  gaussVal_le_eval g (by simp [ellVal_zero])

lemma gaussVal_le_of_isUnit_coeff {g : (intQpBar ℓ)[X]} {d : ℕ} (hg : IsUnit (g.coeff d)) :
    gaussVal ρ g ≤ (ρ : ℝ≥0) * (d : ℝ≥0∞) := by
  simpa [ellVal_eq_zero_iff_isUnit.2 hg] using gaussVal_le_coeff (ρ := ρ) g d

lemma gaussVal_zero_comp_C_mul_X {π : intQpBar ℓ} (hπ : ellVal π.1 = (ρ : ℝ≥0))
    (g : (intQpBar ℓ)[X]) : gaussVal 0 (g.comp (C π * X)) = gaussVal ρ g := by
  refine iInf_congr fun i ↦ ?_
  rw [comp_C_mul_X_coeff, ellVal_val_mul, SubmonoidClass.coe_pow, ellVal_pow, hπ]
  simp [mul_comm]

/-- The leftmost lowest point of the diagram of `g ≠ 0`. -/
lemma exists_first_min (ρ : ℚ≥0) {g : (intQpBar ℓ)[X]} (hg : g ≠ 0) :
    ∃ k : ℕ, ellVal (g.coeff k).1 + (ρ : ℝ≥0) * (k : ℝ≥0∞) = gaussVal ρ g ∧ gaussVal ρ g ≠ ⊤ ∧
      ∀ i < k, gaussVal ρ g < ellVal (g.coeff i).1 + (ρ : ℝ≥0) * (i : ℝ≥0∞) := by
  classical
  obtain ⟨m, hm, h_min⟩ := g.support.exists_min_image
    (fun i ↦ ellVal (g.coeff i).1 + (ρ : ℝ≥0) * (i : ℝ≥0∞)) (support_nonempty.2 hg)
  have h_att : ellVal (g.coeff m).1 + (ρ : ℝ≥0) * (m : ℝ≥0∞) = gaussVal ρ g := by
    refine le_antisymm (le_iInf fun i ↦ ?_) (gaussVal_le_coeff g m)
    by_cases hi : i ∈ g.support
    · exact h_min i hi
    · rw [notMem_support_iff.1 hi, show ((0 : intQpBar ℓ)).1 = 0 from rfl, ellVal_zero, top_add]
      exact le_top
  have h_ex : ∃ k, ellVal (g.coeff k).1 + (ρ : ℝ≥0) * (k : ℝ≥0∞) = gaussVal ρ g := ⟨m, h_att⟩
  refine ⟨Nat.find h_ex, Nat.find_spec h_ex, ?_, fun i hi ↦
    lt_of_le_of_ne (gaussVal_le_coeff g i) fun h ↦ Nat.find_min h_ex hi h.symm⟩
  rw [← h_att]
  refine ENNReal.add_ne_top.2 ⟨fun h ↦ mem_support_iff.1 hm ?_,
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top m)⟩
  exact Subtype.ext (ellVal_eq_top_iff.1 h)

/-- Gauss's lemma: at the sum of the leftmost lowest abscissae a single term of the product
coefficient is strictly smallest. -/
lemma gaussVal_mul (f g : (intQpBar ℓ)[X]) :
    gaussVal ρ (f * g) = gaussVal ρ f + gaussVal ρ g := by
  obtain rfl | hf := eq_or_ne f 0
  · rw [zero_mul, gaussVal_zero_poly, top_add]
  obtain rfl | hg := eq_or_ne g 0
  · rw [mul_zero, gaussVal_zero_poly, add_top]
  have h_term (i j n : ℕ) (h : i + j = n) :
      ellVal (f.coeff i * g.coeff j).1 + (ρ : ℝ≥0) * (n : ℝ≥0∞) =
        (ellVal (f.coeff i).1 + (ρ : ℝ≥0) * (i : ℝ≥0∞)) +
          (ellVal (g.coeff j).1 + (ρ : ℝ≥0) * (j : ℝ≥0∞)) := by
    rw [ellVal_val_mul, ← h, Nat.cast_add, mul_add, add_add_add_comm]
  refine le_antisymm ?_ (le_iInf fun n ↦ ?_)
  swap
  · rw [coeff_mul]
    refine le_ellVal_sum_add fun x hx ↦ ?_
    rw [h_term x.1 x.2 n (mem_antidiagonal.1 hx)]
    exact add_le_add (gaussVal_le_coeff f _) (gaussVal_le_coeff g _)
  obtain ⟨a, ha, ha_top, ha_lt⟩ := exists_first_min ρ hf
  obtain ⟨b, hb, hb_top, hb_lt⟩ := exists_first_min ρ hg
  refine (gaussVal_le_coeff (f * g) (a + b)).trans_eq ?_
  have h_mem : (a, b) ∈ antidiagonal (a + b) := mem_antidiagonal.2 rfl
  rw [coeff_mul, ← add_sum_erase _ _ h_mem]
  set m := ellVal (f.coeff a * g.coeff b).1 with hm_def
  have hm : m + (ρ : ℝ≥0) * ((a + b : ℕ) : ℝ≥0∞) = gaussVal ρ f + gaussVal ρ g := by
    rw [hm_def, h_term a b _ rfl, ha, hb]
  have hm_top : m ≠ ⊤ := fun h ↦ by
    rw [h, top_add] at hm
    exact ENNReal.add_ne_top.2 ⟨ha_top, hb_top⟩ hm.symm
  have h_rest : m < ellVal (∑ x ∈ (antidiagonal (a + b)).erase (a, b),
      f.coeff x.1 * g.coeff x.2).1 := by
    obtain h0 | h0 := ((antidiagonal (a + b)).erase (a, b)).eq_empty_or_nonempty
    · rw [h0, sum_empty, show ((0 : intQpBar ℓ)).1 = 0 from rfl, ellVal_zero]
      exact hm_top.lt_top
    obtain ⟨x, hx, h_min⟩ := ((antidiagonal (a + b)).erase (a, b)).exists_min_image
      (fun x ↦ ellVal (f.coeff x.1 * g.coeff x.2).1) h0
    refine lt_of_lt_of_le ?_ (le_ellVal_sum h_min)
    obtain ⟨hx_ne, hx_sum⟩ := mem_erase.1 hx
    have hx_sum' : x.1 + x.2 = a + b := mem_antidiagonal.1 hx_sum
    refine lt_of_add_lt_add_right (a := (ρ : ℝ≥0) * ((a + b : ℕ) : ℝ≥0∞)) ?_
    rw [hm, h_term x.1 x.2 _ hx_sum']
    rcases lt_trichotomy x.1 a with h | h | h
    · exact ENNReal.add_lt_add_of_lt_of_le hb_top (ha_lt _ h) (gaussVal_le_coeff g _)
    · exact absurd (Prod.ext h (show x.2 = b by omega)) hx_ne
    · exact ENNReal.add_lt_add_of_le_of_lt ha_top (gaussVal_le_coeff f _) (hb_lt _ (by omega))
  rw [ellVal_add_eq_min_of_ne h_rest.ne, min_eq_left h_rest.le]
  exact hm

lemma gaussVal_one : gaussVal ρ (1 : (intQpBar ℓ)[X]) = 0 := by
  simpa using gaussVal_le_of_isUnit_coeff (ρ := ρ) (g := (1 : (intQpBar ℓ)[X])) (d := 0) (by simp)

lemma gaussVal_prod (s : Finset ι) (g : ι → (intQpBar ℓ)[X]) :
    gaussVal ρ (∏ i ∈ s, g i) = ∑ i ∈ s, gaussVal ρ (g i) := by
  induction s using Finset.cons_induction <;> simp [gaussVal_one, gaussVal_mul, *]

/-! ### Generic points -/

/-- Divide `g` by its coefficient of least valuation. -/
lemma exists_eq_C_mul_map_residue_ne_zero (g : (intQpBar ℓ)[X]) :
    ∃ (c : intQpBar ℓ) (q : (intQpBar ℓ)[X]),
      g = C c * q ∧ q.map (residue (intQpBar ℓ)) ≠ 0 ∧ ellVal c.1 = gaussVal 0 g := by
  obtain rfl | hg := eq_or_ne g 0
  · refine ⟨0, 1, by simp, by simp, ?_⟩
    rw [gaussVal_zero_poly]; exact ellVal_zero
  obtain ⟨k, hk, h_top, -⟩ := exists_first_min 0 hg
  have hk' : ellVal (g.coeff k).1 = gaussVal 0 g := by simpa using hk
  have h_dvd (i : ℕ) : g.coeff k ∣ g.coeff i := by
    refine dvd_iff_ellVal_le.2 ?_
    rw [hk']
    simpa using gaussVal_le_coeff (ρ := 0) g i
  have h_ne : g.coeff k ≠ 0 := fun h ↦ h_top (by rw [← hk', h]; exact ellVal_zero)
  obtain ⟨q, hq⟩ : C (g.coeff k) ∣ g := (C_dvd_iff_dvd_coeff _ _).2 h_dvd
  have h_one : q.coeff k = 1 := mul_left_cancel₀ h_ne (by rw [← coeff_C_mul, ← hq, mul_one])
  refine ⟨g.coeff k, q, hq, fun h ↦ ?_, hk'⟩
  have := congrArg (fun p ↦ p.coeff k) h
  simp [h_one] at this

/-- The residue field is infinite, so the product of the reductions has a non-root. -/
lemma exists_forall_isUnit_eval [Finite ι] {q : ι → (intQpBar ℓ)[X]}
    (hq : ∀ i : ι, (q i).map (residue (intQpBar ℓ)) ≠ 0) :
    ∃ y : intQpBar ℓ, ∀ i : ι, IsUnit ((q i).eval y) := by
  cases nonempty_fintype ι
  have h_prod : ∏ i, (q i).map (residue (intQpBar ℓ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ hq i
  obtain ⟨z, hz⟩ : ∃ z, (∏ i, (q i).map (residue (intQpBar ℓ))).eval z ≠ 0 := by
    by_contra! h
    exact h_prod (Polynomial.funext fun z ↦ by rw [h z, eval_zero])
  obtain ⟨y, rfl⟩ := residue_surjective z
  refine ⟨y, fun i ↦ ?_⟩
  rw [eval_prod, prod_ne_zero_iff] at hz
  rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply]
  exact hz i (mem_univ i)

/-- One point `y` with `v(y) ≥ ρ` attains the Gauss valuation of finitely many polynomials. -/
lemma exists_forall_ellVal_eval_eq_gaussVal [Finite ι] (ρ : ℚ≥0) (g : ι → (intQpBar ℓ)[X]) :
    ∃ y : intQpBar ℓ,
      (ρ : ℝ≥0) ≤ ellVal y.1 ∧
      ∀ i : ι, ellVal ((g i).eval y).1 = gaussVal ρ (g i) := by
  obtain ⟨π, hπ⟩ := exists_ellVal_eq (ℓ := ℓ) ρ
  choose c q h_eq hq hc using fun i ↦ exists_eq_C_mul_map_residue_ne_zero ((g i).comp (C π * X))
  obtain ⟨t, ht⟩ := exists_forall_isUnit_eval hq
  refine ⟨π * t, by rw [ellVal_val_mul, hπ]; exact le_self_add, fun i ↦ ?_⟩
  have h_eval : (g i).eval (π * t) = c i * (q i).eval t := by
    have := congrArg (eval t) (h_eq i)
    simpa using this
  rw [h_eval, ellVal_val_mul, ellVal_eq_zero_iff_isUnit.2 (ht i), add_zero, hc,
    gaussVal_zero_comp_C_mul_X hπ]

/-! ### Slopes and roots -/

lemma exists_ellVal_eval_eq_gaussVal (ρ : ℚ≥0) (f : (intQpBar ℓ)[X]) :
    ∃ y : intQpBar ℓ, (ρ : ℝ≥0) ≤ ellVal y.1 ∧ ellVal (f.eval y).1 = gaussVal ρ f := by
  simpa using exists_forall_ellVal_eval_eq_gaussVal ρ fun _ : Unit ↦ f

/-- The diagram of `Y - α` has the two points `(0, v(α))` and `(1, 0)`. -/
lemma gaussVal_X_sub_C (α : intQpBar ℓ) :
    gaussVal ρ (X - C α : (intQpBar ℓ)[X]) = min (ellVal α.1) (ρ : ℝ≥0) := by
  have h0 : (X - C α : (intQpBar ℓ)[X]).coeff 0 = -α := by simp
  have h1 : (X - C α : (intQpBar ℓ)[X]).coeff 1 = 1 := by simp [coeff_C]
  have h2 (i : ℕ) : (X - C α : (intQpBar ℓ)[X]).coeff (i + 1 + 1) = 0 := by
    simp [coeff_X, coeff_C]
  have h_one : ellVal ((1 : intQpBar ℓ)).1 = 0 := ellVal_eq_zero_iff_isUnit.2 isUnit_one
  refine le_antisymm (le_min ?_ ?_) (le_iInf fun i ↦ ?_)
  · refine (gaussVal_le_coeff _ 0).trans_eq ?_
    rw [h0, ellVal_neg, Nat.cast_zero, mul_zero, add_zero]
  · refine (gaussVal_le_coeff _ 1).trans_eq ?_
    rw [h1, h_one, Nat.cast_one, mul_one, zero_add]
  · rcases i with _ | _ | i
    · rw [h0, ellVal_neg, Nat.cast_zero, mul_zero, add_zero]; exact min_le_left _ _
    · rw [zero_add, h1, h_one, Nat.cast_one, mul_one, zero_add]; exact min_le_right _ _
    · rw [h2, show ((0 : intQpBar ℓ)).1 = 0 from rfl, ellVal_zero, top_add]; exact le_top

lemma gaussVal_prod_X_sub_C (R : Multiset (intQpBar ℓ)) :
    gaussVal ρ (R.map fun α : intQpBar ℓ ↦ X - C α).prod =
      (R.map fun α : intQpBar ℓ ↦ min (ellVal α.1) (ρ : ℝ≥0)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp [gaussVal_one]
  | cons α R ih => simp [gaussVal_mul, ih, gaussVal_X_sub_C]

/-- Without integral roots, `‖q(y)‖ = ‖lead‖ ∏ ‖β‖` does not depend on the integral point `y`. -/
lemma ellVal_eval_eq_of_roots_eq_zero {q : (intQpBar ℓ)[X]} (hq : q.roots = 0)
    (y y' : intQpBar ℓ) : ellVal (q.eval y).1 = ellVal (q.eval y').1 := by
  obtain rfl | hq0 := eq_or_ne q 0
  · simp
  set Q : (PadicAlgCl ℓ)[X] := q.map (intQpBar ℓ).subtype with hQ
  have h_far (β : PadicAlgCl ℓ) (hβ : β ∈ Q.roots) (z : intQpBar ℓ) : ‖z.1 - β‖ = ‖β‖ := by
    have h_big : 1 < ‖β‖ := by
      by_contra! h_int
      let b : intQpBar ℓ := ⟨β, h_int⟩
      have h_root : q.eval b = 0 := Subtype.ext <| by
        have h1 : Q.eval β = 0 := isRoot_of_mem_roots hβ
        exact (eval_map_apply (f := (intQpBar ℓ).subtype) (p := q) b).symm.trans h1
      have h_mem : b ∈ q.roots := (mem_roots hq0).2 h_root
      rw [hq] at h_mem
      exact Multiset.notMem_zero _ h_mem
    have h_lt : ‖z.1‖ < ‖-β‖ := by rw [norm_neg]; exact (norm_coe_le_one z).trans_lt h_big
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_lt.ne,
      max_eq_right h_lt.le, norm_neg]
  have h_norm (z : intQpBar ℓ) : ‖(q.eval z).1‖ = ‖Q.leadingCoeff‖ * (Q.roots.map norm).prod := by
    have h_ev : (q.eval z).1 = Q.eval z.1 :=
      (eval_map_apply (f := (intQpBar ℓ).subtype) (p := q) z).symm
    have h_hom := map_multiset_prod (normHom (α := PadicAlgCl ℓ)) (Q.roots.map fun β ↦ z.1 - β)
    rw [Multiset.map_map] at h_hom
    simp only [Function.comp_def, normHom_apply] at h_hom
    rw [h_ev, (IsAlgClosed.splits Q).eval_eq_prod_roots, norm_mul, h_hom,
      Multiset.map_congr rfl fun β hβ ↦ h_far β hβ z]
  exact ellVal_congr_norm ((h_norm y).trans (h_norm y').symm)

lemma exists_eq_mul_prod_roots (g : (intQpBar ℓ)[X]) :
    ∃ q : (intQpBar ℓ)[X],
      g = q * (g.roots.map fun α : intQpBar ℓ ↦ X - C α).prod ∧
      ∀ y : intQpBar ℓ, ellVal (q.eval y).1 = gaussVal 0 g := by
  obtain ⟨q, h_eq, -, hq⟩ := g.exists_prod_multiset_X_sub_C_mul
  have h_fac : g = q * (g.roots.map fun α : intQpBar ℓ ↦ X - C α).prod := by
    rw [mul_comm, h_eq]
  refine ⟨q, h_fac, fun y ↦ ?_⟩
  obtain ⟨z, -, hz⟩ := exists_ellVal_eval_eq_gaussVal 0 q
  have h_flat : gaussVal 0 (g.roots.map fun α ↦ X - C α).prod = 0 := by
    simp [gaussVal_prod_X_sub_C, min_eq_right zero_le]
  have h_sum : gaussVal 0 g = gaussVal 0 q := by
    conv_lhs => rw [h_fac, gaussVal_mul, h_flat, add_zero]
  rw [ellVal_eval_eq_of_roots_eq_zero hq y z, hz, h_sum]

/-- The Newton polygon formula: `v_ρ(g) = v₀(g) + ∑ min(v(α), ρ)`. -/
theorem gaussVal_eq_add_sum_roots (g : (intQpBar ℓ)[X]) :
    gaussVal ρ g =
      gaussVal 0 g + (g.roots.map fun α : intQpBar ℓ ↦ min (ellVal α.1) (ρ : ℝ≥0)).sum := by
  obtain ⟨q, h_eq, hq⟩ := exists_eq_mul_prod_roots g
  obtain ⟨y, -, hy⟩ := exists_ellVal_eval_eq_gaussVal ρ q
  have h_const : gaussVal ρ q = gaussVal 0 g := hy.symm.trans (hq y)
  conv_lhs => rw [h_eq, gaussVal_mul, gaussVal_prod_X_sub_C, h_const]

theorem ellVal_eval_eq_add_sum_roots (g : (intQpBar ℓ)[X]) (y : intQpBar ℓ) :
    ellVal (g.eval y).1 =
      gaussVal 0 g + (g.roots.map fun α : intQpBar ℓ ↦ ellVal (y - α).1).sum := by
  obtain ⟨q, h_eq, hq⟩ := exists_eq_mul_prod_roots g
  have h_eval : g.eval y = q.eval y * (g.roots.map fun α : intQpBar ℓ ↦ y - α).prod := by
    simpa [eval_multiset_prod] using congrArg (eval y) h_eq
  rw [h_eval, ellVal_val_mul, hq, ellVal_multiset_prod, Multiset.map_map, Function.comp_def]

/-! ### Powers of elements near `1`, geometric sums and roots of unity -/

/-- The roots of `(1 + Y) ^ j - (1 + x)` have valuations adding up to `v(x)`; take the largest. -/
lemma exists_one_add_pow_eq {m j : ℕ} (hj : j ∈ Set.Icc 1 m) {x : intQpBar ℓ}
    (hx : (ρ : ℝ≥0) ≤ ellVal x.1) :
    ∃ x' : intQpBar ℓ, (1 + x') ^ j - 1 = x ∧ (↑(ρ / m) : ℝ≥0) ≤ ellVal x'.1 := by
  obtain ⟨hj_pos, hj_le⟩ := hj
  let g : (intQpBar ℓ)[X] := (X + C 1) ^ j - C (1 + x)
  have hg : g.IsMonicOfDegree j := by
    simpa [g] using ((isMonicOfDegree_X_add_one 1).pow j).sub (q := C (1 + x)) (by simpa)
  have h_card : g.roots.card = j :=
    (splits_of_monic hg.monic).natDegree_eq_card_roots.symm.trans hg.natDegree_eq
  have h_flat : gaussVal 0 g = 0 := by
    have h_lead : IsUnit (g.coeff j) := by
      rw [← hg.natDegree_eq, hg.monic.coeff_natDegree]; exact isUnit_one
    simpa using gaussVal_le_of_isUnit_coeff (ρ := 0) h_lead
  have h_zero : g.eval 0 = -x := by simp [g]
  have h_sum : ellVal x.1 = (g.roots.map fun α ↦ ellVal α.1).sum := by
    rw [← ellVal_neg x, ← h_zero, ellVal_eval_eq_add_sum_roots, h_flat, zero_add]
    exact congrArg _ (Multiset.map_congr rfl fun α _ ↦ by rw [zero_sub, ellVal_neg])
  obtain ⟨x', hx', h_max⟩ := g.roots.exists_max_image (fun α : intQpBar ℓ ↦ ellVal α.1)
    (Multiset.card_pos.1 (hj_pos.trans_eq h_card.symm))
  have h_le : (ρ : ℝ≥0) ≤ ellVal x'.1 * m :=
    calc ((ρ : ℝ≥0) : ℝ≥0∞) ≤ (g.roots.map fun α ↦ ellVal α.1).sum := hx.trans_eq h_sum
      _ ≤ j * ellVal x'.1 := by
        simpa [h_card] using Multiset.sum_map_le_sum_map _ (fun _ ↦ ellVal x'.1) h_max
      _ ≤ ellVal x'.1 * m := by grw [mul_comm, hj_le]
  refine ⟨x', ?_, ?_⟩
  · simpa [g, sub_eq_zero, sub_eq_iff_eq_add', add_comm] using isRoot_of_mem_roots hx'
  · rw [NNRat.cast_div, NNRat.cast_natCast, ENNReal.coe_div (Nat.cast_ne_zero.2 (by omega))]
    exact ENNReal.div_le_of_le_mul h_le

lemma geom_sum_range_mul {R : Type*} [CommSemiring R] (α : R) (a b : ℕ) :
    ∑ i ∈ range (a * b), α ^ i = (∑ i ∈ range a, α ^ i) * ∑ k ∈ range b, (α ^ a) ^ k := by
  induction b with
  | zero => simp
  | succ b ih => simp [sum_range_add, ih, pow_add, ← sum_mul, pow_mul, mul_add,
      sum_range_succ, mul_comm]

/-- If `π` divides `α - 1` and `p`, then `π ^ n` divides `∑_{i < p ^ n} α ^ i`: one factor `π`
for each digit. -/
lemma pow_dvd_geom_sum_of_dvd {R : Type*} [CommRing R] {α π : R} {p : ℕ} (h1 : π ∣ α - 1)
    (h2 : π ∣ (p : R)) (n : ℕ) : π ^ n ∣ ∑ i ∈ range (p ^ n), α ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ π, pow_succ p, geom_sum_range_mul]
    refine mul_dvd_mul ih ?_
    have h_split : ∑ k ∈ range p, (α ^ p ^ n) ^ k
        = ∑ k ∈ range p, ((α ^ p ^ n) ^ k - 1) + p := by simp [sum_sub_distrib]
    rw [h_split]
    exact dvd_add (dvd_sum fun k _ ↦ h1.trans
      ((sub_one_dvd_pow_sub_one α _).trans (sub_one_dvd_pow_sub_one _ k))) h2

lemma le_ellVal_geom_sum (hρ : ρ ≤ 1) {α : intQpBar ℓ} (hα : (ρ : ℝ≥0) ≤ ellVal (α - 1).1)
    (n : ℕ) : (n : ℝ≥0∞) * (ρ : ℝ≥0) ≤ ellVal (∑ i ∈ range (ℓ ^ n), α ^ i).1 := by
  obtain ⟨π, hπ⟩ := exists_ellVal_eq (ℓ := ℓ) ρ
  have h1 : π ∣ α - 1 := dvd_iff_ellVal_le.2 (hπ ▸ hα)
  have h2 : π ∣ (ℓ : intQpBar ℓ) := by
    refine dvd_iff_ellVal_le.2 ?_
    have : ((ℓ : intQpBar ℓ)).1 = (ℓ : PadicAlgCl ℓ) := by simp
    rw [hπ, this, ellVal_ell]
    exact_mod_cast hρ
  have h := dvd_iff_ellVal_le.1 (pow_dvd_geom_sum_of_dvd h1 h2 n)
  rwa [SubmonoidClass.coe_pow, ellVal_pow, hπ] at h

/-- `ℓ = Φ(1) = ∏ (1 - μ)` over the primitive roots `μ`, and all factors have the same
valuation because `μ` and `ζ` are powers of each other. -/
lemma ellVal_sub_one_of_isPrimitiveRoot {h : ℕ} {ζ : intQpBar ℓ}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ (h + 1))) :
    ellVal (ζ - 1).1 = (Nat.totient (ℓ ^ (h + 1)) : ℝ≥0∞)⁻¹ := by
  have hℓ : ℓ.Prime := Fact.out
  have hN : 0 < ℓ ^ (h + 1) := pow_pos hℓ.pos _
  have : NeZero (ℓ ^ (h + 1)) := ⟨hN.ne'⟩
  have h_same (μ : intQpBar ℓ) (hμ : μ ∈ primitiveRoots (ℓ ^ (h + 1)) (intQpBar ℓ)) :
      ellVal (1 - μ).1 = ellVal (ζ - 1).1 := by
    have hμ' := (mem_primitiveRoots hN).1 hμ
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hμ'.pow_eq_one
    obtain ⟨j, -, hj⟩ := hμ'.eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [← neg_sub, ellVal_neg]
    refine le_antisymm ?_ ?_
    · have := dvd_iff_ellVal_le.1 (sub_one_dvd_pow_sub_one μ j)
      rwa [hj] at this
    · have := dvd_iff_ellVal_le.1 (sub_one_dvd_pow_sub_one ζ i)
      rwa [hi] at this
  have h_prod : (ℓ : intQpBar ℓ)
      = ∏ μ ∈ primitiveRoots (ℓ ^ (h + 1)) (intQpBar ℓ), (1 - μ) := by
    rw [← eval_one_cyclotomic_prime_pow (R := intQpBar ℓ) (p := ℓ) h,
      cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
    simp
  have h_val : ellVal ((ℓ : intQpBar ℓ)).1 =
      ellVal (∏ μ ∈ primitiveRoots (ℓ ^ (h + 1)) (intQpBar ℓ), (1 - μ)).1 := by rw [← h_prod]
  have h_cast : ((ℓ : intQpBar ℓ)).1 = (ℓ : PadicAlgCl ℓ) := by simp
  rw [h_cast, ellVal_ell, ellVal_prod, sum_congr rfl h_same, sum_const, hζ.card_primitiveRoots,
    nsmul_eq_mul, mul_comm] at h_val
  exact ENNReal.eq_inv_of_mul_eq_one_left h_val.symm

lemma ellVal_pow_sub_one_of_isPrimitiveRoot {h j : ℕ} {ζ : intQpBar ℓ}
    (hζ : IsPrimitiveRoot ζ (ℓ ^ (h + 1))) (hj : j ≠ 0) (hjh : padicValNat ℓ j ≤ h) :
    ellVal (ζ ^ j - 1).1 =
      (ℓ ^ padicValNat ℓ j : ℕ) * (Nat.totient (ℓ ^ (h + 1)) : ℝ≥0∞)⁻¹ := by
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨t, j', hj', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj ℓ hℓ.ne_one
  have ht : padicValNat ℓ (ℓ ^ t * j') = t := by
    simp [padicValNat.mul, hℓ.ne_zero, right_ne_zero_of_mul hj, hj']
  rw [ht] at hjh ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjh
  have h_order : IsPrimitiveRoot (ζ ^ (ℓ ^ t * j')) (ℓ ^ (k + 1)) := by
    have h_cop : Nat.Coprime (ℓ ^ (k + 1)) j' := (hℓ.coprime_iff_not_dvd.2 hj').pow_left _
    have h_gcd : Nat.gcd (ℓ ^ (t + k + 1)) (ℓ ^ t * j') = ℓ ^ t := by
      rw [add_assoc, pow_add, Nat.gcd_mul_left, h_cop.gcd_eq_one, mul_one]
    have h_ord : orderOf (ζ ^ (ℓ ^ t * j')) = ℓ ^ (k + 1) := by
      rw [orderOf_pow' _ hj, ← hζ.eq_orderOf, h_gcd, add_assoc, pow_add,
        Nat.mul_div_cancel_left _ (pow_pos hℓ.pos _)]
    rw [← h_ord]; exact IsPrimitiveRoot.orderOf _
  have h_totient : Nat.totient (ℓ ^ (t + k + 1)) = ℓ ^ t * Nat.totient (ℓ ^ (k + 1)) := by
    simp only [Nat.totient_prime_pow_succ hℓ, pow_add ℓ t k, mul_assoc]
  rw [ellVal_sub_one_of_isPrimitiveRoot h_order, h_totient, Nat.cast_mul,
    ENNReal.mul_inv (by simp) (by simp), ENNReal.mul_inv_cancel_left (by simp [hℓ.ne_zero])]
  simp

lemma ellVal_pow_sub_one_le (hρ : ρ < 1) {m j h : ℕ} (hj : j ∈ Set.Icc 1 m) {ζ : intQpBar ℓ}
    (hζ : ζ ^ ℓ ^ h = 1) (hζρ : ellVal (ζ - 1).1 ≤ (↑(ρ / m) : ℝ≥0)) :
    ellVal (ζ ^ j - 1).1 ≤ (ρ : ℝ≥0) := by
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨hj_pos, hj_le⟩ := hj
  obtain ⟨k, -, hk⟩ : ∃ k ≤ h, orderOf ζ = ℓ ^ k :=
    (Nat.dvd_prime_pow hℓ).1 (orderOf_dvd_of_pow_eq_one hζ)
  -- order `1` is impossible, as then `v(ζ - 1) = ∞`
  obtain - | k := k
  · have h1 : ζ = 1 := orderOf_eq_one_iff.1 (hk.trans (pow_zero ℓ))
    rw [h1, sub_self, show ((0 : intQpBar ℓ)).1 = 0 from rfl, ellVal_zero, top_le_iff] at hζρ
    exact absurd hζρ ENNReal.coe_ne_top
  have h_order : IsPrimitiveRoot ζ (ℓ ^ (k + 1)) := hk ▸ IsPrimitiveRoot.orderOf ζ
  have h_ratio : m * (Nat.totient (ℓ ^ (k + 1)) : ℝ≥0∞)⁻¹ ≤ (ρ : ℝ≥0) := by
    rw [ellVal_sub_one_of_isPrimitiveRoot h_order, NNRat.cast_div, NNRat.cast_natCast,
      ENNReal.coe_div (Nat.cast_ne_zero.2 (by omega))] at hζρ
    exact (mul_le_mul_right hζρ _).trans ENNReal.mul_div_le
  have h_lt : m < Nat.totient (ℓ ^ (k + 1)) := by
    have h_lt_one : m / (Nat.totient (ℓ ^ (k + 1)) : ℝ≥0∞) < 1 := h_ratio.trans_lt (mod_cast hρ)
    simpa [ENNReal.div_lt_iff, hℓ.ne_zero] using h_lt_one
  have h_val_le : padicValNat ℓ j ≤ k := by
    refine Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hℓ.one_lt).1 ?_)
    calc ℓ ^ padicValNat ℓ j ≤ j := Nat.le_of_dvd hj_pos pow_padicValNat_dvd
      _ ≤ m := hj_le
      _ < Nat.totient (ℓ ^ (k + 1)) := h_lt
      _ ≤ ℓ ^ (k + 1) := Nat.totient_le _
  rw [ellVal_pow_sub_one_of_isPrimitiveRoot h_order (Nat.ne_zero_of_lt hj_pos) h_val_le]
  refine le_trans ?_ h_ratio
  gcongr
  exact_mod_cast (Nat.le_of_dvd hj_pos pow_padicValNat_dvd).trans hj_le

end New.Selmer

end
