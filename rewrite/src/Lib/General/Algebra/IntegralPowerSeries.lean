import Lib.CM.Sigma.Basic
import Lib.GLn.SchurModule.Basic
import Lib.General.Algebra.AdicCompletion

/-!
# Integral power series over `ℂ_p`: chain rule, linear substitutions, exponential

Model: coefficient tables. Each coefficient of a substitution sees only finitely many input
coefficients, so identities pass from polynomials to series. The exponential is characterised by
`∂Y = Y ∂g`, `Y(0) = 1`; factorial valuations are Legendre floor sums.
-/

section PadicSeriesDefs

variable {p : ℕ} [Fact p.Prime] {σ : Type}

/-- Series with coefficients in the unit disc, viewed over `ℂ_p`. -/
noncomputable abbrev New.seriesToCp : MvPowerSeries σ (valRingCp p) →+* MvPowerSeries σ ℂ_[p] :=
  MvPowerSeries.map (σ := σ) (valRingCp p).subtype

@[simp]
lemma New.seriesToCp_smul (k : valRingCp p) (f : MvPowerSeries σ (valRingCp p)) :
    seriesToCp (p := p) (σ := σ) (k • f) = (k : ℂ_[p]) • seriesToCp f :=
  rfl

end PadicSeriesDefs

section IntegralSeries

open MvPowerSeries PowerSeries

namespace New

variable {σ : Type*} {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]

lemma mem_range_seriesToCp {f : ℂ_[p]⟦X⟧} :
    f ∈ seriesToCp.range ↔ ∀ n : ℕ, ‖f.coeff n‖ ≤ 1 := by
  constructor
  · rintro ⟨g, rfl⟩ n
    exact (g.coeff (Finsupp.single () n)).property
  · intro hf
    have h (d : Unit →₀ ℕ) : ‖MvPowerSeries.coeff d f‖ ≤ 1 := by
      rw [← PowerSeries.coeff_def (s := d) rfl]; exact hf _
    let g : MvPowerSeries Unit (valRingCp p) := fun d ↦ ⟨MvPowerSeries.coeff d f, h d⟩
    exact ⟨g, MvPowerSeries.ext fun d ↦ rfl⟩

lemma map_pderiv (Ψ : R →+* S) (i : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map Ψ (pderiv i f) = pderiv i (MvPowerSeries.map Ψ f) := by
  ext d
  rw [MvPowerSeries.coeff_map, coeff_pderiv, coeff_pderiv, MvPowerSeries.coeff_map]
  simp

/-- A unit of the disc is a number on the unit circle. -/
@[simp]
lemma isUnit_integer_iff_norm_eq_one {c : valRingCp p} : IsUnit c ↔ ‖(c : ℂ_[p])‖ = 1 := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := h.exists_right_inv
    have hn : ‖(c : ℂ_[p])‖ * ‖(d : ℂ_[p])‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, hd, Subring.coe_one, norm_one]
    refine le_antisymm c.2 ?_
    rw [← hn]
    exact mul_le_of_le_one_right (norm_nonneg _) d.2
  · intro h
    refine isUnit_of_dvd_one ((valRingCp.dvd_iff_norm_le c 1).2 ?_)
    rw [h, Subring.coe_one, norm_one]

@[simp]
lemma constantCoeff_linearSeries [Fintype σ] (c : σ → R) :
    MvPowerSeries.constantCoeff (linearSeries c) = 0 := by
  simp [linearSeries]

end New

end IntegralSeries

section JetChainRule

open MvPowerSeries Finset

/-- Each Taylor coefficient of `∂ᵢF` is one coefficient of `F` times an integer. -/
lemma New.continuous_pderiv_of_continuousMul {σ R : Type*} [CommRing R] [TopologicalSpace R]
    [ContinuousMul R] (i : σ) : Continuous (pderiv (R := R) i) := by
  refine continuous_pi fun d ↦ ?_
  change Continuous fun F : MvPowerSeries σ R ↦ coeff d (pderiv i F)
  simp only [coeff_pderiv]
  exact (continuous_coeff R _).mul continuous_const

/-- A coefficient of `F(a)` depends on finitely many coefficients of `F`. -/
lemma New.exists_finset_coeff_subst_congr {ι κ R : Type*} [CommRing R]
    {a : ι → MvPowerSeries κ R} (ha : HasSubst a) (e : κ →₀ ℕ) :
    ∃ D : Finset (ι →₀ ℕ), ∀ F G : MvPowerSeries ι R,
      (∀ d ∈ D, coeff d F = coeff d G) → coeff e (subst a F) = coeff e (subst a G) := by
  have hfin := coeff_subst_finite ha (fun _ ↦ 1 : MvPowerSeries ι R) e
  refine ⟨hfin.toFinset, fun F G h ↦ ?_⟩
  rw [coeff_subst ha, coeff_subst ha]
  refine finsum_congr fun d ↦ ?_
  by_cases h0 : coeff e (d.prod fun s n ↦ a s ^ n) = 0
  · rw [h0, smul_zero, smul_zero]
  · rw [h d (hfin.mem_toFinset.2 ?_)]
    change (1 : R) • coeff e (d.prod fun s n ↦ a s ^ n) ≠ 0
    rwa [one_smul]

/-- Chain rule `∂_k F(a) = ∑ᵢ (∂ᵢF)(a) ∂_k aᵢ`: at a fixed coefficient replace `F` by a large
enough polynomial, for which it is the product rule. -/
@[simp]
lemma New.pderiv_subst {ι κ R : Type*} [CommRing R] [Fintype ι]
    {a : ι → MvPowerSeries κ R} (ha : HasSubst a) (k : κ) (F : MvPowerSeries ι R) :
    pderiv k (subst a F) = ∑ i : ι, (pderiv i F).subst a * pderiv k (a i) := by
  classical
  have poly (Q : MvPolynomial ι R) : pderiv k (subst a (Q : MvPowerSeries ι R)) =
      ∑ i : ι, (pderiv i (Q : MvPowerSeries ι R)).subst a * pderiv k (a i) := by
    simp only [subst_coe, pderiv_coe]
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hP hQ => simp [hP, hQ, add_mul, sum_add_distrib]
    | mul_X P i hP =>
      simp [hP, add_mul, sum_add_distrib, mul_sum, apply_ite, mul_assoc, Pi.single_apply]
  refine MvPowerSeries.ext fun e ↦ ?_
  choose D hD using fun x : κ →₀ ℕ ↦ New.exists_finset_coeff_subst_congr ha x
  let T : Finset (ι →₀ ℕ) := D (e + Finsupp.single k 1) ∪
    univ.biUnion fun i ↦ (antidiagonal e).biUnion fun x ↦
      (D x.1).image fun d ↦ d + Finsupp.single i 1
  let Q : MvPolynomial ι R := ∑ d ∈ T, MvPolynomial.monomial d (coeff d F)
  have hQ (d : ι →₀ ℕ) (hd : d ∈ T) : coeff d F = coeff d (Q : MvPowerSeries ι R) := by
    rw [MvPolynomial.coeff_coe]
    simp [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hd]
  have lhs : coeff e (pderiv k (subst a F)) =
      coeff e (pderiv k (subst a (Q : MvPowerSeries ι R))) := by
    rw [coeff_pderiv, coeff_pderiv, hD _ F Q fun d hd ↦ hQ d (mem_union_left _ hd)]
  rw [lhs, poly, map_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx ↦ ?_
  congr 1
  refine hD x.1 _ _ fun d hd ↦ ?_
  have hmem : d + Finsupp.single i 1 ∈ T :=
    mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ i,
      mem_biUnion.2 ⟨x, hx, mem_image_of_mem _ hd⟩⟩)
  rw [coeff_pderiv, coeff_pderiv, hQ _ hmem]

/-- `P(∂)(F∘M)(0) = (P(Mᵀ∂)F)(0)`: the gradient transforms by the transpose. -/
lemma New.jet_subst_linearSeries {ι κ R : Type} [CommRing R] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ R) (P : MvPolynomial κ R) :
    ∀ F : MvPowerSeries ι R,
      jet R P (subst (fun i : ι ↦ linearSeries (M i)) F) = jet R (linSubst M P) F := by
  classical
  have hM : HasSubst fun i : ι ↦ linearSeries (M i) :=
    hasSubst_of_constantCoeff_zero fun i ↦ New.constantCoeff_linearSeries (M i)
  have grad (k : κ) (F : MvPowerSeries ι R) :
      pderiv k (subst (fun i : ι ↦ linearSeries (M i)) F) =
        ∑ i : ι, M i k • subst (fun i : ι ↦ linearSeries (M i)) (pderiv i F) := by
    rw [New.pderiv_subst hM]
    refine sum_congr rfl fun i _ ↦ ?_
    have h : pderiv k (linearSeries (M i)) = C (M i k) := by
      simp [linearSeries, pderiv_X, Pi.single_apply, Algebra.smul_def]
    rw [h, Algebra.smul_def, mul_comm]
    rfl
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro F
    have h : constantCoeff (subst (fun i : ι ↦ linearSeries (M i)) F) = constantCoeff F := by
      rw [constantCoeff_subst hM, finsum_eq_single _ 0 fun d hd ↦ ?_]
      · simp
      obtain ⟨i, hi⟩ : ∃ i : ι, d i ≠ 0 := Finsupp.ne_iff.1 hd
      have h0 : (d.prod fun s n ↦ constantCoeff (linearSeries (M s)) ^ n) = 0 :=
        prod_eq_zero (Finsupp.mem_support_iff.2 hi)
          (by rw [New.constantCoeff_linearSeries, zero_pow hi])
      have h1 : constantCoeff (d.prod fun s n ↦ linearSeries (M s) ^ n) = 0 := by
        rw [map_finsuppProd]; simpa only [map_pow] using h0
      rw [h1, smul_zero]
    simp [jet_eq_sum, h]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P k hP =>
    intro F
    have h_lin : linSubst M (P * .X k) = ∑ i : ι, M i k • (linSubst M P * .X i) := by
      simp [linSubst, mul_sum]
    simp only [h_lin, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, jet_mul_X,
      grad, hP]

/-- A linear first-order system has one solution per initial value: the equation determines the
coefficients degree by degree. -/
lemma New.eq_of_pderiv_eq_mul {σ K : Type*} [Field K] [CharZero K] {g Y Z : MvPowerSeries σ K}
    (hY : ∀ k, pderiv k Y = Y * pderiv k g) (hZ : ∀ k, pderiv k Z = Z * pderiv k g)
    (h0 : constantCoeff Y = constantCoeff Z) : Y = Z := by
  classical
  have hD (k : σ) : pderiv k (Y - Z) = (Y - Z) * pderiv k g := by
    rw [map_sub, hY, hZ, sub_mul]
  have key : ∀ n (e : σ →₀ ℕ), e.degree = n → coeff e (Y - Z) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e he
      by_cases h : e = 0
      · rw [h, coeff_zero_eq_constantCoeff_apply, map_sub, h0, sub_self]
      obtain ⟨k, hk⟩ : ∃ k, e k ≠ 0 := Finsupp.ne_iff.1 h
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + Finsupp.single k 1 :=
        ⟨e - Finsupp.single k 1, (tsub_add_cancel_of_le
          (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk))).symm⟩
      rw [map_add, Finsupp.degree_single] at he
      have h1 := congrArg (coeff e') (hD k)
      have h2 : coeff e' ((Y - Z) * pderiv k g) = 0 := by
        rw [coeff_mul]
        refine sum_eq_zero fun x hx ↦ ?_
        have hdeg : x.1.degree + x.2.degree = e'.degree := by
          rw [← map_add, mem_antidiagonal.1 hx]
        rw [ih x.1.degree (by omega) x.1 rfl, zero_mul]
      rw [h2, coeff_pderiv] at h1
      exact (mul_eq_zero.1 h1).resolve_right (by exact_mod_cast Nat.succ_ne_zero (e' k))
  exact sub_eq_zero.1 (MvPowerSeries.ext fun e ↦ by rw [key _ e rfl, map_zero])

end JetChainRule

section PadicExp

open PowerSeries Nat Finset

namespace New

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

/-- `exp a = ∑ aⁿ/n!` for a series `a` without constant term. -/
noncomputable abbrev expSubst (a : MvPowerSeries σ ℂ_[p]) : MvPowerSeries σ ℂ_[p] :=
  (exp ℂ_[p]).subst a

@[simp]
lemma constantCoeff_subst_of_constantCoeff_eq_zero (a : MvPowerSeries σ ℂ_[p])
    (ha : a.constantCoeff = 0) (f : ℂ_[p]⟦X⟧) :
    (subst a f).constantCoeff = constantCoeff f := by
  rw [constantCoeff_subst (.of_constantCoeff_zero ha),
    finsum_eq_single _ 0 fun d hd ↦ by simp [ha, hd]]
  simp

/-- `exp' = exp`, coefficient by coefficient. -/
lemma pderiv_exp_unit :
    MvPowerSeries.pderiv () (exp ℂ_[p] : MvPowerSeries Unit ℂ_[p]) = exp ℂ_[p] := by
  refine MvPowerSeries.ext fun d ↦ ?_
  rw [MvPowerSeries.coeff_pderiv, ← PowerSeries.coeff_def (s := d) rfl,
    ← PowerSeries.coeff_def (s := d + Finsupp.single () 1) (n := d () + 1) (by simp),
    coeff_exp, coeff_exp]
  have h1 : ((d () : ℂ_[p]) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d ())
  have h2 : ((d () ! : ℕ) : ℂ_[p]) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [Nat.factorial_succ, one_div, map_inv₀, map_natCast, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  field_simp

/-- `∂(exp a) = exp a · ∂a`. -/
lemma pderiv_expSubst {a : MvPowerSeries σ ℂ_[p]} (ha : a.constantCoeff = 0) (k : σ) :
    MvPowerSeries.pderiv k (expSubst a) = expSubst a * MvPowerSeries.pderiv k a := by
  have h : MvPowerSeries.HasSubst fun _ : Unit ↦ a := (HasSubst.of_constantCoeff_zero ha).const
  refine (New.pderiv_subst h k _).trans ?_
  rw [Fintype.sum_unique]
  exact congrArg (fun F ↦ MvPowerSeries.subst (fun _ : Unit ↦ a) F * MvPowerSeries.pderiv k a)
    pderiv_exp_unit

/-- `exp(a+b) = exp a · exp b`: both solve `∂Y = Y ∂(a+b)` with `Y(0) = 1`. -/
lemma expSubst_add (a : MvPowerSeries σ ℂ_[p]) {b : MvPowerSeries σ ℂ_[p]}
    (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    expSubst (a + b) = expSubst a * expSubst b := by
  have hab : (a + b).constantCoeff = 0 := by rw [map_add, ha, hb, add_zero]
  refine New.eq_of_pderiv_eq_mul (g := a + b) (fun k ↦ pderiv_expSubst hab k) (fun k ↦ ?_) ?_
  · rw [Derivation.leibniz, pderiv_expSubst ha, pderiv_expSubst hb, map_add, smul_eq_mul,
      smul_eq_mul]
    ring
  · simp [map_mul, constantCoeff_subst_of_constantCoeff_eq_zero, ha, hb, hab]

lemma expSubst_sum {I : Type*} {t : Finset I} {a : I → MvPowerSeries σ ℂ_[p]}
    (h_const : ∀ i : I, (a i).constantCoeff = 0) :
    expSubst (t.sum a) = ∏ i ∈ t, expSubst (a i) := by
  induction t using Finset.cons_induction with
  | empty => simp [PowerSeries.subst_zero_eq_C_constantCoeff]
  | cons i t hi ih =>
    rw [sum_cons, prod_cons, expSubst_add _ (h_const i) (by simp [h_const]), ih]

/-- Split `n = p^v m` with `p ∤ m`; then `‖m‖ = 1` and `‖p‖ = 1/p`. -/
lemma norm_natCast_eq_inv_pow_padicValNat {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = (p : ℝ)⁻¹ ^ padicValNat p n := by
  obtain ⟨v, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have hm0 : m ≠ 0 := fun h0 ↦ hm (h0 ▸ dvd_zero p)
  have hv : padicValNat p n = v := by
    rw [h, padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm, add_zero]
  rw [hv, h, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_p_eq_inv (p := p),
    Nat.Coprime.norm_natCast_eq_one (hp.out.coprime_iff_not_dvd.2 hm) ℂ_[p], mul_one]

/-- `∑_{i=1}^{K} p^{-i} = (1 - p^{-K})/(p-1)`. -/
lemma sum_inv_pow_succ (K : ℕ) :
    ∑ i ∈ range K, ((p : ℝ)⁻¹) ^ (i + 1) = (1 - (p : ℝ)⁻¹ ^ K) / (p - 1) := by
  have h1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, pow_succ]
    field_simp
    ring

/-- Legendre: `v_p(n!) = ∑_{i=1}^{K} ⌊n/p^i⌋` when `n < p^K`. -/
lemma padicValNat_factorial_eq_sum_range {n K : ℕ} (hn : n < p ^ K) :
    padicValNat p n ! = ∑ i ∈ range K, n / p ^ (i + 1) := by
  have h : Nat.log p n < K + 1 := by
    rcases eq_or_ne n 0 with rfl | h0
    · simp
    · exact (Nat.log_lt_of_lt_pow h0 hn).trans (Nat.lt_succ_self K)
  rw [padicValNat_factorial h, sum_Ico_eq_sum_range]
  exact sum_congr (by simp) fun i _ ↦ by rw [add_comm]

/-- Each floor loses less than one; summing the geometric series gives both bounds. -/
lemma padicValNat_factorial_mem_Icc {n K : ℕ} (hn : n < p ^ K) :
    (padicValNat p n ! : ℝ) ∈ Set.Icc ((n : ℝ) / (p - 1) - K) (n / (p - 1)) := by
  have h_pos : (0 : ℝ) < p - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  set q : ℝ := (p : ℝ)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hpq (i : ℕ) : (p : ℝ) ^ i * q ^ i = 1 := by
    rw [← mul_pow, hq, mul_inv_cancel₀ hp0.ne', one_pow]
  have upper (i : ℕ) : ((n / p ^ (i + 1) : ℕ) : ℝ) ≤ n * q ^ (i + 1) := by
    refine (Nat.cast_div_le).trans_eq ?_
    rw [Nat.cast_pow, div_eq_mul_inv, hq, inv_pow]
  have lower (i : ℕ) : (n + 1) * q ^ (i + 1) - 1 ≤ ((n / p ^ (i + 1) : ℕ) : ℝ) := by
    have h : n + 1 ≤ p ^ (i + 1) * (n / p ^ (i + 1) + 1) :=
      Nat.lt_mul_div_succ n (pow_pos hp.out.pos _)
    have h' : (n : ℝ) + 1 ≤ (p : ℝ) ^ (i + 1) * (((n / p ^ (i + 1) : ℕ) : ℝ) + 1) := by
      exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' (pow_nonneg hq0 (i + 1))
    rw [mul_right_comm, hpq, one_mul] at this
    linarith
  have small : (n + 1) * q ^ K ≤ 1 := by
    have h : (n : ℝ) + 1 ≤ (p : ℝ) ^ K := by exact_mod_cast hn
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg hq0 K)).trans_eq (hpq K)
  rw [padicValNat_factorial_eq_sum_range hn, Nat.cast_sum]
  constructor
  · have h := sum_le_sum fun i (_ : i ∈ range K) ↦ lower i
    rw [sum_sub_distrib, ← mul_sum, sum_inv_pow_succ, sum_const, card_range, nsmul_one] at h
    refine le_trans (sub_le_sub_right ?_ _) h
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right h_pos, ← hq]
    linear_combination small
  · have h := sum_le_sum fun i (_ : i ∈ range K) ↦ upper i
    rw [← mul_sum, sum_inv_pow_succ, ← hq] at h
    refine h.trans ?_
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right h_pos]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (pow_nonneg hq0 K))

lemma rpow_le_norm_factorial {n : ℕ} : p ^ (-(n / (p - 1)) : ℝ) ≤ ‖(n ! : ℂ_[p])‖ := by
  have h := (padicValNat_factorial_mem_Icc (p := p) (n.lt_pow_self hp.out.one_lt)).2
  rw [norm_natCast_eq_inv_pow_padicValNat n.factorial_ne_zero, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg p.cast_nonneg]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) (neg_le_neg h)

@[simp]
lemma subst_rescale_eq_subst_smul {c : ℂ_[p]} (a : MvPowerSeries σ ℂ_[p]) (ha : HasSubst a)
    (f : ℂ_[p]⟦X⟧) :
    (rescale c f).subst a = f.subst (c • a) := by
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' c) ha, subst_smul ha, subst_X ha]

end New

end PadicExp

section JetRename

open MvPolynomial Finsupp

/-- Renaming variables on both sides leaves `P(∂)F(0)` unchanged. -/
lemma New.jet_rename {σ τ R : Type} (e : σ ↪ τ) [CommRing R] {P : MvPolynomial σ R}
    {Q : MvPolynomial τ R} (h : rename e P = Q) (F : MvPowerSeries σ R) :
    jet R Q (F.rename e) = jet R P F := by
  subst h
  induction P using MvPolynomial.induction_on' with
  | monomial d r => simp [rename_monomial, ← embDomain_eq_mapDomain, prod, jet_monomial]
  | add P Q hP hQ => simp [hP, hQ]

end JetRename
