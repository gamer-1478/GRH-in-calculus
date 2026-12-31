import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# Coefficient rings with a large residue field

Model: adjoin a root of unity of order `ℓ ^ k - 1`. The degree grows at most linearly in `k`
(the powers `ζ ^ ℓ ^ j`, `j < k`, are only rotated by symmetries), the number of residues grows
like `ℓ ^ k`, and `(a k + 2) / ℓ ^ k → 0`.
-/

namespace New.Selmer

open IsDiscreteValuationRing IsLocalRing IntermediateField Module Polynomial Finset

variable {ℓ : ℕ} [ThePrime ℓ]

/-- If `‖x‖ < 1` and `x` has degree `d`, then `‖x‖ ^ d ≤ ‖ℓ‖`: the constant coefficient is `±` the
product of `d` conjugates, all of size `‖x‖`. -/
lemma norm_pow_natDegree_minpoly_le {x : PadicAlgCl ℓ} (hx : ‖x‖ < 1) :
    ‖x‖ ^ (minpoly ℚ_[ℓ] x).natDegree ≤ ‖(ℓ : PadicAlgCl ℓ)‖ := by
  have h_int : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  have h_pos : (minpoly ℚ_[ℓ] x).natDegree ≠ 0 := (minpoly.natDegree_pos h_int).ne'
  set Q := (minpoly ℚ_[ℓ] x).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) with hQ
  have h_monic : Q.Monic := (minpoly.monic h_int).map _
  have h_splits : Q.Splits := IsAlgClosed.splits Q
  have h_card : Q.roots.card = (minpoly ℚ_[ℓ] x).natDegree := by
    rw [← h_splits.natDegree_eq_card_roots, hQ, natDegree_map]
  have h_norms : Q.roots.map (normHom (α := PadicAlgCl ℓ)) = Q.roots.map fun _ ↦ ‖x‖ := by
    refine Multiset.map_congr rfl fun y hy ↦ ?_
    refine norm_eq_of_aeval_minpoly_eq_zero ?_
    rw [← aeval_map_algebraMap (PadicAlgCl ℓ), ← hQ, coe_aeval_eq_eval]
    exact isRoot_of_mem_roots hy
  have h_coeff : ‖(minpoly ℚ_[ℓ] x).coeff 0‖ = ‖x‖ ^ (minpoly ℚ_[ℓ] x).natDegree := by
    have h0 := h_splits.coeff_zero_eq_leadingCoeff_mul_prod_roots
    rw [h_monic.leadingCoeff, mul_one] at h0
    rw [← norm_algebraMap' (PadicAlgCl ℓ), ← coeff_map, ← hQ, h0, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, ← normHom_apply, map_multiset_prod, h_norms,
      Multiset.map_const', Multiset.prod_replicate, h_card]
  have h_lt : ‖(minpoly ℚ_[ℓ] x).coeff 0‖ < (ℓ : ℝ) ^ (0 : ℤ) := by
    rw [h_coeff, zpow_zero]; exact pow_lt_one₀ (norm_nonneg x) hx h_pos
  rw [← h_coeff, norm_p_eq_inv (p := ℓ)]
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ 0).1 h_lt

/-- The ramification index of `O` is at most the degree of any field containing `O`. -/
lemma addVal_ell_le_finrank (O : CoeffRing ℓ) (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] K] (hK : ∀ x ∈ (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)), x ∈ K) :
    addVal O (ℓ : ↑O) ≤ finrank ℚ_[ℓ] K := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  have h_small : ‖(ϖ : PadicAlgCl ℓ)‖ < 1 :=
    (O.norm_le_one ϖ).lt_of_ne (mt (O.isUnit_iff_norm_eq_one ϖ).2 hϖ.not_isUnit)
  have h_dvd : (ℓ : ↑O) ∣ ϖ ^ (minpoly ℚ_[ℓ] (ϖ : PadicAlgCl ℓ)).natDegree := by
    rw [O.dvd_iff_norm_le]
    push_cast
    rw [norm_pow]
    exact norm_pow_natDegree_minpoly_le h_small
  have h_deg : (minpoly ℚ_[ℓ] (ϖ : PadicAlgCl ℓ)).natDegree ≤ finrank ℚ_[ℓ] K := by
    let w : K := ⟨_, hK _ ϖ.2⟩
    rw [show (ϖ : PadicAlgCl ℓ) = (w : PadicAlgCl ℓ) from rfl, ← K.minpoly_eq]
    exact minpoly.natDegree_le w
  refine (addVal_le_iff_dvd.2 h_dvd).trans ?_
  rw [hϖ.addVal_pow]
  exact Nat.cast_le.2 h_deg

/-- A product over one period does not change when the starting point is rotated. -/
lemma prod_range_rotate_of_periodic {R : Type*} [CommRing R] [IsDomain R] {k : ℕ} {g : ℕ → R}
    (h_per : ∀ j, g (j + k) = g j) (h_ne : ∀ j, g j ≠ 0) (m : ℕ) :
    ∏ j ∈ range k, g (m + j) = ∏ j ∈ range k, g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := prod_range_succ' (fun j ↦ g (m + j)) k
    rw [prod_range_succ, h_per m, add_zero] at h1
    rw [← ih]
    refine (mul_right_cancel₀ (h_ne m) (h1.trans ?_)).symm
    simp only [add_assoc, add_comm 1]

/-- A root of unity of order dividing `ℓ ^ k - 1` has degree at most `k`: the polynomial
`∏_{j < k} (T - ζ ^ ℓ ^ j)` is invariant under all symmetries. -/
lemma natDegree_minpoly_le_of_pow_eq_one {k : ℕ} [NeZero k] {ζ : PadicAlgCl ℓ}
    (hζ : ζ ^ (ℓ ^ k - 1) = 1) : (minpoly ℚ_[ℓ] ζ).natDegree ≤ k := by
  have h_frob : ζ ^ ℓ ^ k = ζ := by
    rw [← Nat.sub_add_cancel (Nat.one_le_pow k ℓ (NeZero.pos ℓ)), pow_succ, hζ, one_mul]
  let f : (PadicAlgCl ℓ)[X] := ∏ j ∈ range k, (X - C (ζ ^ ℓ ^ j))
  have h_fix (σ : Gp ℓ) : f.map (σ : PadicAlgCl ℓ →+* PadicAlgCl ℓ) = f := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, σ ζ = ζ ^ ℓ ^ m := exists_apply_eq_pow not_dvd_pow_sub_one hζ σ
    have h_each (j : ℕ) : (X - C (ζ ^ ℓ ^ j)).map (σ : PadicAlgCl ℓ →+* PadicAlgCl ℓ)
        = X - C (ζ ^ ℓ ^ (m + j)) := by
      simp [hm, ← pow_mul, ← pow_add]
    simp only [f, Polynomial.map_prod, h_each]
    refine prod_range_rotate_of_periodic (g := fun j ↦ X - C (ζ ^ ℓ ^ j)) (fun j ↦ ?_)
      (fun j ↦ X_sub_C_ne_zero _) m
    rw [add_comm j k, pow_add ℓ, pow_mul, h_frob]
  have h_lifts : f ∈ lifts (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
    refine (lifts_iff_coeff_lifts _).2 fun n ↦ ?_
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ ?_
    have := congrArg (fun p ↦ p.coeff n) (h_fix σ)
    simpa using this
  have h_monic : f.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
  obtain ⟨g, hg_map, hg_deg, hg_monic⟩ := lifts_and_degree_eq_and_monic h_lifts h_monic
  have h_root : aeval ζ g = 0 := by
    rw [aeval_def, ← eval_map, hg_map, eval_prod]
    exact prod_eq_zero (mem_range.2 (NeZero.pos k)) (by simp)
  calc (minpoly ℚ_[ℓ] ζ).natDegree ≤ g.natDegree :=
        natDegree_le_of_dvd (minpoly.dvd _ _ h_root) hg_monic.ne_zero
    _ = f.natDegree := natDegree_eq_of_degree_eq hg_deg
    _ = k := by simp [f, natDegree_finsetProd_X_sub_C_eq_card]

/-- Since `∏_{0 < i < m} (1 - ζ ^ i) = m` is a unit, the powers `ζ ^ i`, `i < m`, have distinct
residues. -/
lemma le_card_residueField_of_isPrimitiveRoot {O : CoeffRing ℓ} {m : ℕ} (hm : ¬ℓ ∣ m) {ζ : ↑O}
    (hζ : IsPrimitiveRoot (ζ : PadicAlgCl ℓ) m) : m ≤ Nat.card (ResidueField O) := by
  have : Finite (ResidueField O) := Ring.HasFiniteQuotients.finiteQuotient (not_a_field O)
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ dvd_zero ℓ)
  have : NeZero m := ⟨hm0⟩
  have hζO : IsPrimitiveRoot ζ m := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  have h_unit : IsUnit (m : ↑O) := by
    refine (O.isUnit_iff_norm_eq_one _).2 ?_
    push_cast
    rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm)
  have h_prod := (h_unit.map (residue O)).ne_zero
  rw [← hζO.prod_one_sub_pow_eq_order, map_prod, prod_ne_zero_iff] at h_prod
  set ρ := residue O ζ with hρ
  have h_ne_one (n : ℕ) (h0 : 0 < n) (hn : n < m) : ρ ^ n ≠ 1 := fun h ↦ by
    refine h_prod (n - 1) (mem_range.2 (by omega)) ?_
    rw [Nat.sub_add_cancel h0, map_sub, map_one, map_pow, ← hρ, h, sub_self]
  have hρ0 : ρ ≠ 0 := fun h ↦ by
    have h1 : ρ ^ m = 1 := by rw [hρ, ← map_pow, hζO.pow_eq_one, map_one]
    rw [h, zero_pow hm0] at h1
    exact zero_ne_one h1
  have h_inj : Function.Injective fun i : Fin m ↦ ρ ^ (i : ℕ) := by
    intro i j h
    wlog hij : (i : ℕ) ≤ j generalizing i j
    · exact (this h.symm (le_of_not_ge hij)).symm
    by_contra h_ne
    have h_lt : (i : ℕ) < j := lt_of_le_of_ne hij fun e ↦ h_ne (Fin.ext e)
    refine h_ne_one (j - i) (by omega) (by omega) (mul_left_cancel₀ (pow_ne_zero i hρ0) ?_)
    rw [← pow_add, Nat.add_sub_cancel' hij, mul_one]
    exact h.symm
  simpa using Nat.card_le_card_of_injective _ h_inj

variable (ℓ) in
/-- Exponential growth beats linear growth: `(a k + 2) / ℓ ^ k → 0`. -/
lemma exists_mul_add_one_lt_pow_sub_one (a : ℕ) : ∃ k : ℕ, 0 < k ∧ a * k + 1 < ℓ ^ k - 1 := by
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  have h0 : (0 : ℝ) ≤ (ℓ : ℝ)⁻¹ := by positivity
  have h1 : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hℓ
  have h_lim : Filter.Tendsto
      (fun k : ℕ ↦ (a : ℝ) * (k * (ℓ : ℝ)⁻¹ ^ k) + 2 * (ℓ : ℝ)⁻¹ ^ k) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_self_mul_const_pow_of_lt_one h0 h1).const_mul (a : ℝ)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul 2)
  obtain ⟨k, hk, hk0⟩ :=
    ((h_lim.eventually_lt_const one_pos).and (Filter.eventually_gt_atTop 0)).exists
  have h_real : (a : ℝ) * k + 2 < (ℓ : ℝ) ^ k := by
    have h_pos : (0 : ℝ) < (ℓ : ℝ) ^ k := by positivity
    rw [show (a : ℝ) * (k * (ℓ : ℝ)⁻¹ ^ k) + 2 * (ℓ : ℝ)⁻¹ ^ k
      = ((a : ℝ) * k + 2) / (ℓ : ℝ) ^ k by rw [inv_pow]; ring, div_lt_one h_pos] at hk
    exact hk
  have h_nat : a * k + 2 < ℓ ^ k := by exact_mod_cast h_real
  exact ⟨k, hk0, by omega⟩

variable (ℓ) in
/-- Beyond every coefficient ring there is one whose residue field is larger than `c · e + 1`,
`e` its ramification index. -/
lemma frequently_lt_card_residueField (c : ℕ) :
    ∃ᶠ O : CoeffRing ℓ in Filter.atTop,
      c * addVal O (ℓ : ↑O) + 1 < Nat.card (ResidueField O) := by
  refine Filter.frequently_atTop.2 ?_
  rintro ⟨_, K₀, rfl⟩
  -- degree `d` before adjoining; choose `k` with `c d k + 1 < ℓ ^ k - 1`
  set d : ℕ := finrank ℚ_[ℓ] K₀ with hd
  obtain ⟨k, hk0, hk⟩ := exists_mul_add_one_lt_pow_sub_one ℓ (c * d)
  have : NeZero k := ⟨hk0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) (ℓ ^ k - 1)
  have hζ_int : IsIntegral ℚ_[ℓ] ζ := Algebra.IsIntegral.isIntegral ζ
  have : IsCyclotomicExtension {ℓ ^ k - 1} ℚ_[ℓ] ℚ_[ℓ]⟮ζ⟯ :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ_[ℓ]
  have : FiniteDimensional ℚ_[ℓ] ℚ_[ℓ]⟮ζ⟯ := adjoin.finiteDimensional hζ_int
  have : IsGalois ℚ_[ℓ] ℚ_[ℓ]⟮ζ⟯ := IsCyclotomicExtension.isGalois {ℓ ^ k - 1} _ _
  let K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := ⟨K₀.1 ⊔ ℚ_[ℓ]⟮ζ⟯⟩
  obtain ⟨O, hO⟩ : ∃ O : CoeffRing ℓ, ∀ x : PadicAlgCl ℓ,
      x ∈ (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)) ↔ ‖x‖ ≤ 1 ∧ x ∈ K.1 :=
    ⟨⟨_, K, rfl⟩, fun x ↦ Iff.rfl⟩
  have h_le : finrank ℚ_[ℓ] K ≤ d * k := by
    refine (finrank_sup_le _ _).trans (Nat.mul_le_mul_left d ?_)
    rw [adjoin.finrank hζ_int]
    exact natDegree_minpoly_le_of_pow_eq_one hζ.pow_eq_one
  have hζ_mem : ζ ∈ (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)) := (hO ζ).2
    ⟨(hζ.isOfFinOrder (NeZero.ne _)).norm_eq_one.le,
      (le_sup_right : ℚ_[ℓ]⟮ζ⟯ ≤ K.1) (mem_adjoin_simple_self _ ζ)⟩
  refine ⟨O, fun x hx ↦ (hO x).2 ⟨hx.1, (le_sup_left : K₀.1 ≤ K.1) hx.2⟩, ?_⟩
  have h_e : addVal O (ℓ : ↑O) ≤ (d * k : ℕ) :=
    (addVal_ell_le_finrank O K.1 fun x hx ↦ ((hO x).1 hx).2).trans (Nat.cast_le.2 h_le)
  have h_res : ℓ ^ k - 1 ≤ Nat.card (ResidueField O) :=
    le_card_residueField_of_isPrimitiveRoot not_dvd_pow_sub_one (ζ := ⟨ζ, hζ_mem⟩) hζ
  have h_nat : c * (d * k) + 1 < ℓ ^ k - 1 := by rwa [← mul_assoc]
  calc c * addVal O (ℓ : ↑O) + 1 ≤ c * (d * k : ℕ) + 1 := by gcongr
    _ < (ℓ ^ k - 1 : ℕ) := by exact_mod_cast h_nat
    _ ≤ Nat.card (ResidueField O) := Nat.cast_le.2 h_res

end New.Selmer
