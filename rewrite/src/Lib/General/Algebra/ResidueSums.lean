import Lib.DiscreteSeries.FlenstedJensen.Defs

/-!
# Residue sums from partial fractions and the behaviour at infinity

`F/p = ∑ rᵢ/(t - xᵢ)` with `rᵢ = F(xᵢ)/p'(xᵢ)`; multiplying by `t` and letting `t → ∞` computes
`∑ rᵢ` (the residue at infinity).
-/

noncomputable section

open Finset Polynomial Lagrange Filter Topology

namespace New.DiscreteSeries

section Residues

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} {F : ℝ[X]}

/-- `p'(xᵢ) = ∏_{j ≠ i} (xᵢ - xⱼ)`. -/
lemma eval_derivative_nodal (x : ι → ℝ) (i : ι) :
    (derivative (nodal univ x)).eval (x i) = ∏ j ∈ univ.erase i, (x i - x j) := by
  rw [nodal, derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single i]
  · simp [eval_prod]
  · intro j _ hj
    have : i ∈ univ.erase j := by simp [Ne.symm hj]
    simp [eval_prod, Finset.prod_eq_zero this]
  · simp

/-- Partial fractions: `F(t) = ∑ᵢ rᵢ ∏_{j≠i}(t - xⱼ)` when `deg F < #poles`. -/
lemma eval_eq_sum_residue_mul (hx : Function.Injective x) (h_degree : F.natDegree < Fintype.card ι)
    (t : ℝ) :
    F.eval t = ∑ i, F.eval (x i) / (derivative (nodal univ x)).eval (x i)
      * ∏ j ∈ univ.erase i, (t - x j) := by
  have h := eq_interpolate (s := univ) (v := x) (f := F) hx.injOn
    (degree_le_natDegree.trans_lt (Nat.cast_lt.2 h_degree))
  conv_lhs => rw [h]
  rw [interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_derivative_nodal, eval_mul, eval_C, Lagrange.basis, eval_prod, div_eq_mul_inv,
    mul_assoc, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp [basisDivisor, mul_comm]

/-- The residues of `F/p` add up to `1` if `deg F + 1 = deg p` and to `0` below that. -/
theorem sum_eval_div_eval_derivative_nodal (hx : Function.Injective x) (hF : F.Monic)
    (h_degree : F.natDegree < Fintype.card ι) :
    ∑ i, F.eval (x i) / (derivative (nodal univ x)).eval (x i) =
      if F.natDegree + 1 = Fintype.card ι then 1 else 0 := by
  set r := fun i ↦ F.eval (x i) / (derivative (nodal univ x)).eval (x i) with hr
  -- `t F(t) / p(t) → ∑ rᵢ`
  have h1 : Tendsto (fun t ↦ t * F.eval t / (nodal univ x).eval t) atTop (𝓝 (∑ i, r i)) := by
    have hterm : ∀ i, Tendsto (fun t : ℝ ↦ r i * (t / (t - x i))) atTop (𝓝 (r i)) := by
      intro i
      have h : Tendsto (fun t : ℝ ↦ 1 + x i * (t - x i)⁻¹) atTop (𝓝 (1 + x i * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul
          (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-x i) tendsto_id)))
      have h' : Tendsto (fun t : ℝ ↦ t / (t - x i)) atTop (𝓝 1) := by
        refine (by simpa using h : Tendsto _ atTop (𝓝 (1 : ℝ))).congr' ?_
        filter_upwards [eventually_gt_atTop (x i)] with t ht
        have : t - x i ≠ 0 := sub_ne_zero.2 ht.ne'
        field_simp; ring
      simpa using tendsto_const_nhds.mul h'
    refine (tendsto_finsetSum _ fun i _ ↦ hterm i).congr' ?_
    have : ∀ᶠ t in atTop, ∀ i, x i < t := eventually_all.2 fun i ↦ eventually_gt_atTop _
    filter_upwards [this] with t ht
    have hne : ∀ i, t - x i ≠ 0 := fun i ↦ sub_ne_zero.2 (ht i).ne'
    rw [eval_eq_sum_residue_mul hx h_degree t, eval_nodal, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_prod_erase univ (fun j ↦ t - x j) (mem_univ i)]
    have : ∏ j ∈ univ.erase i, (t - x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ hne j
    simp only [hr]; field_simp
  -- growth of polynomials gives the same limit
  have h2 : Tendsto (fun t ↦ t * F.eval t / (nodal univ x).eval t) atTop
      (𝓝 (if F.natDegree + 1 = Fintype.card ι then 1 else 0)) := by
    sorry -- leading terms: both monic, degrees `deg F + 1 ≤ card ι`
  exact tendsto_nhds_unique h1 h2

/-- With one more pole at `c`, the residues at the `xᵢ` are minus the residue at `c`. -/
theorem sum_eval_div_sub_mul_eval_derivative_nodal (hx : Function.Injective x) {c : ℝ}
    (hc : ∀ i, c ≠ x i) (h_degree : F.natDegree < Fintype.card ι) :
    ∑ i, F.eval (x i) / ((x i - c) * (derivative (nodal univ x)).eval (x i)) =
      -(F.eval c / (nodal univ x).eval c) := by
  have hne : ∀ i, c - x i ≠ 0 := fun i ↦ sub_ne_zero.2 (hc i)
  have hp : ∏ j, (c - x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ hne j
  rw [eval_eq_sum_residue_mul hx h_degree c, eval_nodal, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase univ (fun j ↦ c - x j) (mem_univ i),
    mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun j _ ↦ hne j), ← neg_sub c (x i)]
  ring

end Residues

section Signs

variable {M : ℕ} {x : Fin M → ℝ}

private lemma erase_eq_union (i : Fin M) : univ.erase i = Ioi i ∪ Iio i := by
  ext j; simp [ne_iff_lt_or_gt, or_comm]

private lemma disj (i : Fin M) : Disjoint (Ioi i) (Iio i) :=
  Finset.disjoint_left.2 fun _ h h' ↦ lt_asymm (mem_Ioi.1 h) (mem_Iio.1 h')

/-- Decreasing nodes: exactly `i` factors of `p'(xᵢ)` are negative. -/
lemma derivative_nodal_sign_of_strictAnti (hx : StrictAnti x) (i : Fin M) :
    0 < (-1) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) := by
  have h : (-1) ^ (i : ℕ) * ∏ j ∈ univ.erase i, (x i - x j)
      = (∏ j ∈ Ioi i, (x i - x j)) * ∏ j ∈ Iio i, (x j - x i) := by
    rw [erase_eq_union, Finset.prod_union (disj i), ← Fin.card_Iio, mul_left_comm,
      ← Finset.prod_neg]
    simp_rw [neg_sub]
  rw [eval_derivative_nodal, h]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

/-- Increasing nodes: exactly `M - 1 - i` factors are negative. -/
lemma derivative_nodal_sign_of_strictMono (hx : StrictMono x) (i : Fin M) :
    0 < (-1) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) := by
  have h : (-1) ^ (M - 1 - (i : ℕ)) * ∏ j ∈ univ.erase i, (x i - x j)
      = (∏ j ∈ Ioi i, (x j - x i)) * ∏ j ∈ Iio i, (x i - x j) := by
    rw [erase_eq_union, Finset.prod_union (disj i), ← Fin.card_Ioi, ← mul_assoc, ← Finset.prod_neg]
    simp_rw [neg_sub]
  rw [eval_derivative_nodal, h]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

end Signs

end New.DiscreteSeries

end
