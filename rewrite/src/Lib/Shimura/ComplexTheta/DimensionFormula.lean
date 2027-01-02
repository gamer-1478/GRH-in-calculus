import Lib.General.Analysis.HolomorphicIntegrals
import Lib.Shimura.ComplexTheta.AppellHumbertData

/-!
# Theta series: convergence, dimension of the space, base points, multipliers

Appell–Humbert data `(B, χ)` with positive Riemann form `E` on a full lattice `L ⊂ V`.

* theta series converge by Gaussian decay against lattice counting;
* a nonzero theta function comes from averaging a Gaussian over `L` and computing one Fourier
  coefficient;
* the pairing `∫_{V/L} conj (T_x f (0)) T_x g (b) dx`, times a Gaussian in `b`, does not depend on
  `b`, being both holomorphic and antiholomorphic (a reproducing kernel);
* with finite Fourier analysis on `dual / L` this gives `(dim)² = [dual : L]` and irreducibility.
-/

noncomputable section

namespace New

open FourierTransform Complex Module MeasureTheory QuotientAddGroup
  LinearMap.BilinForm Submodule ComplexConjugate
open scoped Real

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

include hB hf

omit hp

omit hf

/-! ### Convergence of theta series -/

omit hB in
/-- `∑_{l ∈ L} e^{-‖l‖}` converges: `e^{-t} ≤ n!/tⁿ` and `∑ ‖l‖^{-n}` converges for large `n`. -/
private lemma summable_exp_neg_norm :
    Summable fun l : L ↦ Real.exp (-‖(l : V)‖) := by
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  set n : ℕ := Module.finrank ℤ L + 1 with hn
  have h_rpow : Summable fun l : L ↦ ‖l‖ ^ (-(n : ℝ)) :=
    ZLattice.summable_norm_rpow L _ (by rw [hn]; push_cast; linarith)
  refine (h_rpow.mul_left (n.factorial : ℝ)).of_norm_bounded_eventually ?_
  filter_upwards [(Set.finite_singleton (0 : L)).compl_mem_cofinite] with l hl
  have h_pos : 0 < ‖(l : V)‖ := norm_pos_iff.2 fun h ↦ hl (Subtype.ext h)
  have h_fact : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h := Real.pow_div_factorial_le_exp (‖(l : V)‖) h_pos.le n
  change ‖Real.exp (-‖(l : V)‖)‖ ≤ (n.factorial : ℝ) * ‖(l : V)‖ ^ (-(n : ℝ))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, Real.rpow_neg h_pos.le,
    Real.rpow_natCast]
  refine (inv_anti₀ (div_pos (pow_pos h_pos n) h_fact) h).trans_eq ?_
  rw [inv_div, div_eq_mul_inv]

/-- Normal convergence of theta series. `T c` are real-linear maps of `V`, analytic in `c` near
`b`, with `Re B(x, T_b x) > 0` for `x ≠ 0`. The series over `l ∈ L` of `exp (exponent q l) / χ l`,
`exponent q l = ξ (u + T c l) - B l z - B l (T c l) / 2`, `q = (c, ξ, u, z)`, converges at `c = b`
and its sum is analytic in `q` there. -/
lemma IsAppellHumbert.summable_and_analyticAt_tsum {P : Type*} {b : P} [FinComplexSpace P]
    {T : P → V →L[ℝ] V} (hT : ∀ᶠ c : P in nhds b, ∀ x : V, AnalyticAt ℂ (fun c' : P ↦ T c' x) c)
    (hpos : ∀ x ≠ (0 : V), 0 < (B x (T b x)).re) (p : StrongDual ℂ V × V × V) :
    let exponent : P × StrongDual ℂ V × V × V → V → ℂ :=
      fun (c, ξ, u, z) (l : V) ↦ ξ (u + T c l) - B l z - B l (T c l) / 2
    let term (q : P × StrongDual ℂ V × V × V) (l : L) : ℂ := (exponent q l).exp / χ l
    Summable (term (b, p)) ∧ AnalyticAt ℂ (fun q : P × StrongDual ℂ V × V × V ↦ tsum (term q))
      (b, p) := by
  intro exponent term
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  -- coercivity at `c = b`
  have h_cont : Continuous fun x : V ↦ (B x (T b x)).re := by fun_prop
  have h_hom (r : ℝ) (x : V) : (B (r • x) (T b (r • x))).re = r ^ 2 * (B x (T b x)).re := by
    rw [map_smul, map_smul, _root_.smul_apply, (B x).map_smul_of_tower, Complex.smul_re,
      Complex.smul_re, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨c₀, hc₀, h_coer⟩ := exists_mul_norm_sq_le _ h_cont h_hom hpos
  have T_cont : ContinuousAt T b :=
    continuousAt_clm_apply.2 fun x ↦ (hT.self_of_nhds x).continuousAt
  set δ : ℝ := c₀ / (2 * (‖B‖ + 1)) with hδ
  have hδ_pos : 0 < δ := by positivity
  set τ : ℝ := ‖T b‖ + δ
  set R : ℝ := ‖p‖ + 1
  set M : ℝ := R * τ + ‖B‖ * R
  -- one bound for all parameters near `(b, p)`
  let g (l : L) : ℝ := Real.exp (R ^ 2 + (M + 1) ^ 2 / c₀) * Real.exp (-‖(l : V)‖)
  have g_summable : Summable g := summable_exp_neg_norm.mul_left _
  have near : ∀ᶠ q : P × StrongDual ℂ V × V × V in nhds (b, p),
      ‖T q.1 - T b‖ < δ ∧ ‖q.2 - p‖ < 1 := by
    have h1 : ContinuousAt (fun q : P × StrongDual ℂ V × V × V ↦ ‖T q.1 - T b‖) (b, p) :=
      ((T_cont.comp_of_eq continuousAt_fst rfl).sub continuousAt_const).norm
    have h2 : ContinuousAt (fun q : P × StrongDual ℂ V × V × V ↦ ‖q.2 - p‖) (b, p) := by fun_prop
    exact (h1.eventually_lt_const (by simpa using hδ_pos)).and
      (h2.eventually_lt_const (by simp))
  have bound : ∀ᶠ q in nhds (b, p), ∀ l, ‖term q l‖ ≤ g l := by
    filter_upwards [near] with q ⟨hqT, hqp⟩ l
    obtain ⟨c, ξ, u, z⟩ := q
    replace hqT : ‖T c - T b‖ < δ := hqT
    replace hqp : ‖(ξ, u, z) - p‖ < 1 := hqp
    set x : V := (l : V)
    have h_q : ‖(ξ, u, z)‖ ≤ R := by
      have h := norm_le_norm_add_norm_sub' (ξ, u, z) p
      exact h.trans (by simp only [R]; linarith)
    have hξ : ‖ξ‖ ≤ R := (norm_fst_le (ξ, u, z)).trans h_q
    have hu : ‖u‖ ≤ R := ((norm_fst_le (u, z)).trans (norm_snd_le (ξ, u, z))).trans h_q
    have hz : ‖z‖ ≤ R := ((norm_snd_le (u, z)).trans (norm_snd_le (ξ, u, z))).trans h_q
    have hTc : ‖T c‖ ≤ τ := by
      have h := norm_le_norm_add_norm_sub' (T c) (T b)
      exact h.trans (by simp only [τ]; linarith [hqT.le])
    have hTx : ‖T c x‖ ≤ τ * ‖x‖ := (T c).le_of_opNorm_le hTc x
    have hR : 0 ≤ R := (norm_nonneg _).trans h_q
    have h_linear : (ξ (u + T c x)).re ≤ R * (R + τ * ‖x‖) := by
      refine (re_le_norm _).trans ((ξ.le_of_opNorm_le hξ _).trans ?_)
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hu hTx)) hR
    have h_B (y w : V) : ‖B y w‖ ≤ ‖B‖ * ‖y‖ * ‖w‖ :=
      ((B y).le_opNorm w).trans (mul_le_mul_of_nonneg_right (B.le_opNorm y) (norm_nonneg w))
    have h_Bz : -(B x z).re ≤ ‖B‖ * ‖x‖ * R := by
      refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ((h_B x z).trans ?_))
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    have h_quad : c₀ / 2 * ‖x‖ ^ 2 ≤ (B x (T c x)).re := by
      have h_split : T c x = T b x + (T c - T b) x := by rw [_root_.sub_apply]; abel
      have h_err : |(B x ((T c - T b) x)).re| ≤ c₀ / 2 * ‖x‖ ^ 2 := by
        have h1 : ‖(T c - T b) x‖ ≤ δ * ‖x‖ := (T c - T b).le_of_opNorm_le hqT.le x
        have h2 : ‖B‖ * δ ≤ c₀ / 2 := by
          rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [norm_nonneg B]
        refine (abs_re_le_norm _).trans ((h_B _ _).trans ?_)
        calc ‖B‖ * ‖x‖ * ‖(T c - T b) x‖ ≤ ‖B‖ * ‖x‖ * (δ * ‖x‖) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (‖B‖ * δ) * ‖x‖ ^ 2 := by ring
          _ ≤ c₀ / 2 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      rw [h_split, map_add, Complex.add_re]
      linarith [h_coer x, (abs_le.1 h_err).1]
    have h_square : (M + 1) * ‖x‖ - c₀ / 4 * ‖x‖ ^ 2 ≤ (M + 1) ^ 2 / c₀ := by
      rw [le_div_iff₀ hc₀]
      nlinarith [sq_nonneg (c₀ * ‖x‖ - 2 * (M + 1))]
    have h_re : (exponent (c, ξ, u, z) x).re ≤ R ^ 2 + (M + 1) ^ 2 / c₀ - ‖x‖ := by
      change (ξ (u + T c x) - B x z - B x (T c x) / 2).re ≤ _
      rw [Complex.sub_re, Complex.sub_re, Complex.div_ofNat_re]
      have h_M : R * (R + τ * ‖x‖) + ‖B‖ * ‖x‖ * R = R ^ 2 + M * ‖x‖ := by
        simp only [M]
        ring
      linarith
    calc ‖term (c, ξ, u, z) l‖ = Real.exp (exponent (c, ξ, u, z) x).re := by
          simp only [term, norm_div, norm_exp, hB.norm_eq_one _ l.prop, div_one, x]
      _ ≤ Real.exp (R ^ 2 + (M + 1) ^ 2 / c₀ - ‖x‖) := Real.exp_le_exp.mpr h_re
      _ = g l := by simp only [g, x, sub_eq_add_neg, Real.exp_add]
  refine ⟨g_summable.of_norm_bounded bound.self_of_nhds, ?_⟩
  -- the sum is an integral against counting measure; differentiate under it
  have : Countable L := by
    let e := (Module.Free.chooseBasis ℤ L).equivFun
    exact e.injective.countable
  letI : MeasurableSpace L := ⊤
  have h_diff : ∀ᶠ q in nhds (b, p), ∀ l : L,
      DifferentiableAt ℂ (fun q ↦ term q l) q := by
    filter_upwards [hT.prod_inl_nhds p] with q hq l
    have hTq : DifferentiableAt ℂ (fun q' : P × StrongDual ℂ V × V × V ↦ T q'.1 l) q :=
      (hq l).differentiableAt.comp q differentiableAt_fst
    change DifferentiableAt ℂ (fun q' : P × StrongDual ℂ V × V × V ↦
      exp (q'.2.1 (q'.2.2.1 + T q'.1 l) - B l q'.2.2.2 - B l (T q'.1 l) / 2) / χ l) q
    fun_prop
  have h_int : AnalyticAt ℂ (fun q ↦ ∫ l, term q l ∂Measure.count) (b, p) :=
    analyticAt_of_eventually_differentiableAt
      (eventually_differentiableAt_integral (g := g)
        (integrable_count_iff.2 g_summable.norm) (fun q ↦ by fun_prop)
        (by filter_upwards [h_diff, bound] with q h1 h2 l using ⟨h1 l, h2 l⟩))
  refine h_int.congr ?_
  filter_upwards [bound] with q hq
  have h_sum : Summable fun l ↦ ‖term q l‖ :=
    g_summable.of_nonneg_of_le (fun l ↦ norm_nonneg _) hq
  rw [integral_countable (integrable_count_iff.2 h_sum)]
  exact tsum_congr fun l ↦ by simp [Measure.real, term]

/-- For data with `Re B(x, x) > 0`, the series `K(x, y) = ∑_{l ∈ L} poincareTerm x y l`: (a)
converges; (b) is continuous; (c) is a theta function in `y`; (d) has mean `(χ 0)⁻¹` on the
diagonal; (e) is nonzero somewhere. -/
lemma IsAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean
    (h_pos : ∀ x ≠ (0 : V), 0 < (B x x).re) :
    -- (a)
    (∀ x y : V, Summable (hB.poincareTerm x y)) ∧
    -- (b)
    Continuous ↿hB.poincareSeries ∧
    -- (c)
    (∀ x : V, hB.poincareSeries x ∈ B.thetaSpace χ) ∧
    -- (d)
    quotMean L.toAddSubgroup (fun x : V ↦ hB.poincareSeries x x) = (χ 0)⁻¹ ∧
    -- (e)
    ∃ w : V, hB.poincareSeries w w ≠ 0 := by
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  have : Countable L := by
    let e := (Module.Free.chooseBasis ℤ L).equivFun
    exact e.injective.countable
  -- `summable_and_analyticAt_tsum` with `T = id`, at `(ξ, u, z) = (B x, y - x, y)`
  let t : StrongDual ℂ V × V × V → L → ℂ :=
    fun p (l : L) ↦ (p.1 (p.2.1 + l) - B l p.2.2 - B l l / 2).exp / χ l
  have series (p : StrongDual ℂ V × V × V) :
      Summable (t p) ∧ AnalyticAt ℂ (fun q ↦ tsum (t q)) p := by
    have h := hB.summable_and_analyticAt_tsum (P := ℂ) (b := 0)
      (T := fun _ ↦ ContinuousLinearMap.id ℝ V) (.of_forall fun _ _ ↦ analyticAt_const) h_pos p
    refine ⟨h.1, ?_⟩
    have h_incl : AnalyticAt ℂ (fun q : StrongDual ℂ V × V × V ↦ ((0 : ℂ), q)) p :=
      analyticAt_const.prod analyticAt_id
    exact h.2.comp_of_eq h_incl rfl
  have mean : (quotMean L.toAddSubgroup fun x ↦ hB.poincareSeries x x) = (χ 0)⁻¹ := by
    -- on the diagonal the series is a Fourier series on `V ⧸ L`; take its constant coefficient
    let c : L → ℂ := fun l ↦ exp (-(B l l / 2)) / χ l
    have h_term (x : V) (l : L) : hB.poincareTerm x x l = 𝐞 (B.riemannForm x l) * c l := by
      have h : exp (B x (x - x + l) - B l x - B l l / 2)
          = 𝐞 (B.riemannForm x l) * exp (-(B l l / 2)) := by
        rw [coe_fourierChar_eq_exp, ← exp_add, sub_self, zero_add]
        congr 1
        linear_combination hB.sub_eq_riemannForm x (l : V)
      rw [IsAppellHumbert.poincareTerm, h, mul_div_assoc]
    have c_summable : Summable c := by
      refine (series (B 0, 0 - 0, 0)).1.congr fun l ↦ ?_
      change hB.poincareTerm 0 0 l = c l
      rw [h_term]
      simp
    have hD := (isPosRiemann_of_re_pos h_pos).isDualFamily (L := L)
    have coef := hD.tsum_coeff_eq_quotMean
      (fun l : L ↦ (⟨l, hB.le_dualLattice l.prop⟩ : B.dualLattice)) (S := {0}) (c := c)
      (fun l ↦ ⟨fun h ↦ Set.mem_singleton_iff.2
          (Subtype.ext (by have h' := congrArg Subtype.val h; exact h')),
        fun h ↦ by obtain rfl := Set.mem_singleton_iff.1 h; rfl⟩) c_summable
    have h_series : (fun x : V ↦ hB.poincareSeries x x)
        = fun x : V ↦ ∑' l : L, (𝐞 (B.riemannForm x l) : ℂ) * c l :=
      funext fun x ↦ tsum_congr (h_term x)
    rw [h_series, ← coef, tsum_singleton (0 : L) c]
    simp [c]
  refine ⟨fun x y ↦ (series (B x, y - x, y)).1, ?_, fun x ↦ ⟨fun y ↦ ?_, fun m hm z ↦ ?_⟩, mean, ?_⟩
  · have h_cont : Continuous fun p : StrongDual ℂ V × V × V ↦ tsum (t p) :=
      continuous_iff_continuousAt.2 fun p ↦ (series p).2.continuousAt
    exact h_cont.comp (f := fun p : V × V ↦ (B p.1, p.2 - p.1, p.2)) (by fun_prop)
  · exact (series _).2.differentiableAt.comp (f := fun y ↦ (B x, y - x, y)) y (by fun_prop)
  · -- translating `y` by `m` shifts the index by `m`
    have alg (a₁ a₂ a₃ a₄ c d : ℂ) (hc : c ≠ 0) (h4 : a₄ ≠ 0) (h : a₁ * a₄ = a₂ * a₃) :
        a₁ / d = c * a₂ * (a₃ / (c * d * a₄)) := by
      have h_num : c * a₂ * a₃ = a₁ * (c * a₄) := by linear_combination (-c) * h
      rw [mul_div_assoc', h_num, show c * d * a₄ = d * (c * a₄) by ring,
        mul_div_mul_right _ _ (mul_ne_zero hc h4)]
    have shift (l : L) : hB.poincareTerm x (z + m) l =
        χ m * (B m z + B m m / 2).exp * hB.poincareTerm x z ((⟨m, hm⟩ : L) + l) := by
      have h_exp : exp (B x (z + m - x + l) - B l (z + m) - B l l / 2)
            * exp (π * I * B.riemannForm l m)
          = exp (B m z + B m m / 2)
            * exp (B x (z - x + (m + l)) - B (m + l) z - B (m + l) (m + l) / 2) := by
        rw [← exp_add, ← exp_add, show z + m - x + (l : V) = z - x + (m + l) by abel]
        congr 1
        simp only [map_add, _root_.add_apply]
        linear_combination (-1 / 2 : ℂ) * hB.sub_eq_riemannForm (l : V) m
      simp only [IsAppellHumbert.poincareTerm, Submodule.coe_add]
      rw [hB.semicharacter m hm l l.prop]
      exact alg _ _ _ _ _ _ (hB.ne_zero hm) (exp_ne_zero _) h_exp
    change ∑' l : L, hB.poincareTerm x (z + m) l
      = χ m * (B m z + B m m / 2).exp * ∑' l : L, hB.poincareTerm x z l
    rw [← (Equiv.addLeft (⟨m, hm⟩ : L)).tsum_eq (hB.poincareTerm x z), ← tsum_mul_left]
    exact tsum_congr shift
  · by_contra! h_zero
    rw [funext h_zero, quotMean_const] at mean
    exact inv_ne_zero (hB.ne_zero (zero_mem L)) mean.symm

omit [IsFullRankLattice L] in
/-- `B(iu, v) + i B(u, v)`, twice `i` times the part of `B` complex-linear in `u`, is symmetric. -/
lemma IsAppellHumbert.linearPart_symm (u v : V) :
    B (I • u) v + I * B u v = B (I • v) u + I * B v u := by
  have h1 (x y : V) : (B x (I • y)).re = -(B x y).im := by rw [map_smul, smul_eq_mul, I_mul_re]
  apply Complex.ext
  · rw [add_re, add_re, I_mul_re, I_mul_re, hB.re_symm (I • u) v, hB.re_symm (I • v) u, h1, h1]
    ring
  · have h2 (x y : V) : (B (I • x) y).im = -(B (I • x) (I • y)).re := by rw [h1, neg_neg]
    rw [add_im, add_im, I_mul_im, I_mul_im, h2, h2, hB.re_symm (I • u), hB.re_symm u v]

/-- `S(u, v) = (i/2) (C(iu, v) + i C(u, v))`, minus the part of `C` complex-linear in `u`. -/
private def shiftForm (C : RealComplexForm V) : RealComplexForm V :=
  (I / 2) • (C ∘L .lsmul ℝ ℂ I + I • C)

omit [IsFullRankLattice L] hB hp in
private lemma shiftForm_apply (C : RealComplexForm V) (u v : V) :
    shiftForm C u v = I / 2 * (C (I • u) v + I * C u v) := rfl

omit [IsFullRankLattice L] hp in
private lemma IsAppellHumbert.shiftForm_symm (u v : V) : shiftForm B u v = shiftForm B v u := by
  rw [shiftForm_apply, shiftForm_apply, hB.linearPart_symm u v]

omit [IsFullRankLattice L] hp in
private lemma IsAppellHumbert.shiftForm_self_im (u : V) : (shiftForm B u u).im = -(B u u).im := by
  have h : (B (I • u) u).re = -(B u u).im := by
    rw [hB.re_symm, map_smul, smul_eq_mul, I_mul_re]
  rw [shiftForm_apply, show I / 2 * (B (I • u) u + I * B u u)
      = I * (B (I • u) u + I * B u u) / 2 by ring, div_ofNat_im, I_mul_im, add_re, I_mul_re, h]
  ring

include hp

/-- A nonzero theta function exists: the Poincaré series of the hermitian gauge `B + S` is nonzero
somewhere. -/
lemma IsAppellHumbert.exists_mem_thetaSpace_ne_zero : ∃ f ∈ B.thetaSpace χ, f ≠ 0 := by
  have h_riem : (B + shiftForm B).riemannForm = B.riemannForm := by
    refine LinearMap.ext₂ fun u v ↦ ?_
    rw [riemannForm_def, riemannForm_def]
    simp only [_root_.add_apply, hB.shiftForm_symm v u, add_sub_add_right_eq_sub]
  have hB' : IsAppellHumbert (B + shiftForm B) χ :=
    { re_symm := fun u v ↦ by
        simp only [_root_.add_apply, add_re, hB.re_symm u v, hB.shiftForm_symm u v]
      norm_eq_one := hB.norm_eq_one
      semicharacter := fun l hl m hm ↦ by rw [h_riem]; exact hB.semicharacter l hl m hm }
  have pos : ∀ x ≠ (0 : V), 0 < ((B + shiftForm B) x x).re := fun x hx ↦ by
    have h : ((B + shiftForm B) x x).re = π * B.riemannForm x (I • x) := by
      have h2 := two_pi_mul_riemannForm_I_smul (B := B) x
      have h_i : B (I • x) (I • x) = I * B (I • x) x := by
        rw [map_smul (B (I • x)), smul_eq_mul]
      rw [h_i, I_mul_re] at h2
      rw [_root_.add_apply, _root_.add_apply, add_re, shiftForm_apply,
        show I / 2 * (B (I • x) x + I * B x x) = I * (B (I • x) x + I * B x x) / 2 by ring,
        div_ofNat_re, I_mul_re, add_im, I_mul_im]
      linarith
    rw [h]
    exact mul_pos Real.pi_pos (hp.riemannForm_pos x hx)
  obtain ⟨-, -, series_mem, -, w, hw⟩ := hB'.poincareSeries_mem_thetaSpace_and_quotMean pos
  have mem := hB'.exp_mul_mem_thetaSpace hB h_riem (fun _ _ ↦ rfl) (series_mem w)
  exact ⟨_, mem, fun h_zero ↦ mul_ne_zero (exp_ne_zero _) hw (congrFun h_zero w)⟩

/-- `L` has finite index in its dual. -/
lemma IsAppellHumbert.finite_dualLattice_quotient :
    Finite (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup) := by
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  have := ZLattice.module_free ℝ B.dualLattice
  have := ZLattice.module_finite ℝ B.dualLattice
  refine (finiteQuotient_iff _).mpr ?_
  rw [(submoduleOfEquivOfLe hB.le_dualLattice).finrank_eq, ZLattice.rank ℝ, ZLattice.rank ℝ]

/-! ### The reproducing pairing -/

omit [IsFullRankLattice L] hB hp in
/-- A function that is holomorphic and also of the form `b ↦ conj (G (-b))`, `G` holomorphic, is
constant. -/
private lemma eq_of_eq_conj_neg {F G : V → ℂ} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ b, F b = conj (G (-b))) (b : V) : F b = F 0 := by
  refine is_const_of_fderiv_eq_zero (𝕜 := ℂ) hF (fun a ↦ ?_) b 0
  ext v
  have hF1 := (hF a).hasFDerivAt.restrictScalars ℝ
  have hG1 := Complex.conjCLE.hasFDerivAt.comp a
    (((hG (-a)).hasFDerivAt.restrictScalars ℝ).comp a (hasFDerivAt_id (𝕜 := ℝ) a).neg)
  have h_fun : F = Complex.conjCLE ∘ (G ∘ Neg.neg) := funext h
  rw [← h_fun] at hG1
  have h_eq := hF1.unique hG1
  have h_app (w : V) : fderiv ℂ F a w = conj (fderiv ℂ G (-a) (-w)) :=
    congrArg (fun A : V →L[ℝ] ℂ ↦ A w) h_eq
  have h2 := h_app (I • v)
  rw [map_smul, ← smul_neg, map_smul, smul_eq_mul, smul_eq_mul, map_mul, conj_I, ← h_app v] at h2
  have h3 : (2 * I) * fderiv ℂ F a v = 0 := by linear_combination h2
  simpa using (mul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)

-- the two definitions use their own variables, so that they carry no hypothesis on `(B, χ)`
/-- The integrand `conj (T_x f (0)) * T_x g (b)`. -/
private def pairFun {W : Type} [FinComplexSpace W] {M : Submodule ℤ W}
    {C : ThetaTori.LatticeForm M} {ψ : W → ℂ} (f g : C.thetaSpace ψ) (b x : W) : ℂ :=
  conj (C.thetaShift x f 0) * C.thetaShift x g b

/-- The pairing `exp (S(b,b)/2) * ∫_{V/L} conj (T_x f (0)) T_x g (b) dx`. -/
private def pairing {W : Type} [FinComplexSpace W] {M : Submodule ℤ W} [IsFullRankLattice M]
    {C : ThetaTori.LatticeForm M} {ψ : W → ℂ} (f g : C.thetaSpace ψ) (b : W) : ℂ :=
  exp (shiftForm C b b / 2) * quotMean M.toAddSubgroup (pairFun f g b)

omit [IsFullRankLattice L] hp in
private lemma continuous_uncurry_pairFun (f g : B.thetaSpace χ) :
    Continuous fun p : V × V ↦ pairFun f g p.1 p.2 := by
  have hf_cont : Continuous (f : V → ℂ) := f.prop.1.continuous
  have hg_cont : Continuous (g : V → ℂ) := g.prop.1.continuous
  simp only [pairFun, thetaShift_apply]
  fun_prop

omit [IsFullRankLattice L] hp in
/-- The integrand is `L`-periodic: the translate changes both factors by one unit scalar. -/
private lemma isContPeriodic_pairFun (f g : B.thetaSpace χ) (b : V) :
    IsContPeriodic L.toAddSubgroup (pairFun f g b) := by
  refine ⟨(continuous_uncurry_pairFun f g).comp (f := fun x : V ↦ (b, x)) (by fun_prop),
    fun l hl x ↦ ?_⟩
  set c : ℂ := exp (-(π * I * B.riemannForm x l)) * χ l with hc
  have h_shift (h : B.thetaSpace χ) : B.thetaShift (l + x) h = c • B.thetaShift x h := by
    rw [add_comm l x]
    exact hB.thetaShift_add_eq_smul_of_mem h.prop x hl
  have h_unit : conj c * c = 1 := by
    have h_norm : ‖c‖ = 1 := by simp [hc, norm_exp, hB.norm_eq_one l hl]
    rw [conj_mul', h_norm]
    norm_num
  simp only [pairFun, h_shift, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [mul_mul_mul_comm, h_unit, one_mul]

omit hp in
private lemma differentiable_pairing (f g : B.thetaSpace χ) : Differentiable ℂ (pairing f g) := by
  have h_gauge : Differentiable ℂ fun b : V ↦ exp (shiftForm B b b / 2) := by
    have h := ((differentiable_of_symm (shiftForm B) hB.shiftForm_symm).clm_apply
      differentiable_id).mul_const ((2 : ℂ)⁻¹)
    simpa only [id_eq, div_eq_mul_inv] using h.cexp
  refine h_gauge.mul fun b₀ ↦ ?_
  have h_out (c x : V) : pairFun f g c (QuotientAddGroup.mk x : V ⧸ L.toAddSubgroup).out
      = pairFun f g c x := (isContPeriodic_pairFun f g c).apply_out_mk x
  have h_cont (a : V) (q : V ⧸ L.toAddSubgroup) :
      ContinuousAt (Function.uncurry fun (c : V) (q : V ⧸ L.toAddSubgroup) ↦ pairFun f g c q.out)
        (a, q) := by
    refine (((IsOpenQuotientMap.id.prodMap
      QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff).1 ?_).continuousAt
    refine (continuous_uncurry_pairFun f g).congr fun p ↦ ?_
    exact (h_out p.1 p.2).symm
  have h_diff (a : V) (q : V ⧸ L.toAddSubgroup) :
      DifferentiableAt ℂ (fun c : V ↦ pairFun f g c q.out) a := by
    have hg_diff : Differentiable ℂ (g : V → ℂ) := g.prop.1
    simp only [pairFun, thetaShift_apply]
    fun_prop
  exact ((isAnalyticFamily_of_differentiable
    (.of_forall fun a q ↦ ⟨h_cont a q, h_diff a q⟩)).analyticAt_integral _).differentiableAt

omit hp in
/-- Swapping the two functions and the sign of `b` conjugates the pairing: translate `x` by `b`. -/
private lemma pairing_eq_conj_neg (f g : B.thetaSpace χ) (b : V) :
    pairing f g b = conj (pairing g f (-b)) := by
  have h_gauge : shiftForm B (-b) (-b) = shiftForm B b b := by
    rw [map_neg, map_neg, _root_.neg_apply, neg_neg]
  have h_exp (x : V) :
      conj (-(B x x / 2)) + -(B x b + B x x / 2) + shiftForm B b b / 2 =
        -(B (x + b) (x + b) / 2) + conj (-(B (x + b) (-b) + B (x + b) (x + b) / 2))
          + conj (shiftForm B b b / 2) := by
    apply Complex.ext <;>
      simp [map_add, map_neg, map_div₀, map_ofNat, hB.re_symm b x, hB.shiftForm_self_im] <;> ring
  have h_pt (x : V) : exp (shiftForm B b b / 2) * pairFun f g b x
      = conj (exp (shiftForm B (-b) (-b) / 2) * pairFun g f (-b) (x + b)) := by
    have h := congrArg exp (h_exp x)
    simp only [exp_add, exp_conj] at h
    simp only [pairFun, thetaShift_apply, h_gauge, map_mul, Complex.conj_conj, map_zero, zero_add,
      show -b + (x + b) = x by abel, add_comm b x]
    linear_combination (conj ((f : V → ℂ) x) * (g : V → ℂ) (x + b)) * h
  have h_mean (c : ℂ) (F : V → ℂ) : c * quotMean L.toAddSubgroup F
      = quotMean L.toAddSubgroup fun x ↦ c * F x := (quotMean_const_mul c F).symm
  have h_conj (F : V → ℂ) : conj (quotMean L.toAddSubgroup F)
      = quotMean L.toAddSubgroup fun x ↦ conj (F x) := by
    unfold quotMean
    open scoped New.IsDualFamily in exact integral_conj.symm
  unfold pairing
  rw [← quotMean_translate (isContPeriodic_pairFun g f (-b)) b, h_mean, h_mean, h_conj]
  exact congrArg _ (funext h_pt)

omit hp in
/-- **Reproducing property**: the pairing does not depend on `b`. -/
private lemma pairing_eq_pairing_zero (f g : B.thetaSpace χ) (b : V) :
    pairing f g b = pairing f g 0 :=
  eq_of_eq_conj_neg (differentiable_pairing f g) (differentiable_pairing g f)
    (pairing_eq_conj_neg f g) b

omit hp in
private lemma pairing_swap (f g : B.thetaSpace χ) (b : V) :
    pairing g f b = conj (pairing f g 0) := by
  rw [pairing_eq_pairing_zero g f b, pairing_eq_conj_neg g f 0, neg_zero]

omit hp in
private lemma pairing_zero_add (f g g' : B.thetaSpace χ) :
    pairing f (g + g') 0 = pairing f g 0 + pairing f g' 0 := by
  have h : pairFun f (g + g') 0 = fun x ↦ pairFun f g 0 x + pairFun f g' 0 x := by
    funext x
    simp only [pairFun, Submodule.coe_add, map_add, Pi.add_apply, mul_add]
  unfold pairing quotMean
  rw [h, integral_add (isContPeriodic_pairFun f g 0).integrable_out
    (isContPeriodic_pairFun f g' 0).integrable_out, mul_add]

omit hp in
private lemma pairing_zero_smul (f g : B.thetaSpace χ) (c : ℂ) :
    pairing f (c • g) 0 = c * pairing f g 0 := by
  have h : pairFun f (c • g) 0 = fun x ↦ c * pairFun f g 0 x := by
    funext x
    simp only [pairFun, Submodule.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  unfold pairing
  rw [h, quotMean_const_mul, mul_left_comm]

/-- If there are `n` independent theta functions `s i`, then `n`-tuples of theta functions embed in
the functions on `dual / L`, by `t ↦ (q ↦ ∑ i, ⟨T_q s_i, t_i⟩)`. -/
lemma IsAppellHumbert.exists_injective_to_dual_quotient {n : ℕ} {s : Fin n → B.thetaSpace χ}
    (hs : LinearIndependent ℂ s) :
    ∃ ψ : (Fin n → B.thetaSpace χ) →ₗ[ℂ]
        (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup → ℂ),
      Function.Injective ψ := by
  let coeff (q : B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup) :
      (Fin n → B.thetaSpace χ) →ₗ[ℂ] ℂ :=
    { toFun := fun t ↦ ∑ i, pairing (hB.thetaShiftEnd q.out (s i)) (t i) 0
      map_add' := fun t t' ↦ by
        simp only [Pi.add_apply, pairing_zero_add, Finset.sum_add_distrib]
      map_smul' := fun c t ↦ by
        simp only [Pi.smul_apply, pairing_zero_smul, Finset.mul_sum, RingHom.id_apply,
          smul_eq_mul] }
  refine ⟨.pi coeff, (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_⟩
  -- every Fourier coefficient of `x ↦ ∑ i, pairFun (t i) (s i) b x` vanishes
  have coef_zero (b : V) (a : B.dualLattice) :
      quotMean L.toAddSubgroup
        (fun x ↦ 𝐞 (B.riemannForm x a) * ∑ i, pairFun (t i) (s i) b x) = 0 := by
    obtain ⟨⟨l, hl : (l : V) ∈ L⟩, out_eq⟩ := mk_out_eq_add (L.submoduleOf _).toAddSubgroup a
    have h_zero : ∑ i, pairing (hB.thetaShiftEnd (a + l) (s i)) (t i) 0 = 0 := by
      rw [← out_eq]
      exact congrFun ht _
    have h_swap : ∑ i, pairing (t i) (hB.thetaShiftEnd (a + l) (s i)) (b - a) = 0 := by
      simp only [pairing_swap (hB.thetaShiftEnd (a + l) (s _)), ← map_sum, h_zero, map_zero]
    -- `T_x T_{a+l} s (b - a)` is a unit times `𝐞(E(x, a))` times `T_x s (b)`
    set c : ℂ := exp (-(π * I * B.riemannForm a l)) * χ l *
      exp (-(B a (b - a) + B a a / 2)) with hc
    have hc_ne : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero (exp_ne_zero _) (hB.ne_zero hl)) (exp_ne_zero _)
    have h_term (x : V) (i : Fin n) : pairFun (t i) (hB.thetaShiftEnd (a + l) (s i)) (b - a) x
        = c * (𝐞 (B.riemannForm x a) * pairFun (t i) (s i) b x) := by
      have h1 : B.thetaShift x (B.thetaShift (a + l) (s i)) (b - a)
          = c * 𝐞 (B.riemannForm x a) * B.thetaShift x (s i) b := by
        rw [hB.thetaShift_add_eq_smul_of_mem (s i).prop (a : V) hl, map_smul, Pi.smul_apply,
          hB.thetaShift_comm x (a : V), Pi.smul_apply, thetaShift_apply (a := (a : V)),
          sub_add_cancel, smul_eq_mul, smul_eq_mul, hc]
        ring
      change conj (B.thetaShift x (t i) 0) * B.thetaShift x (B.thetaShift (a + l) (s i)) (b - a)
        = c * (𝐞 (B.riemannForm x a) * (conj (B.thetaShift x (t i) 0) * B.thetaShift x (s i) b))
      rw [h1]
      ring
    have h_sum : ∑ i, pairing (t i) (hB.thetaShiftEnd (a + l) (s i)) (b - a)
        = exp (shiftForm B (b - a) (b - a) / 2) * c * quotMean L.toAddSubgroup
          (fun x ↦ 𝐞 (B.riemannForm x a) * ∑ i, pairFun (t i) (s i) b x) := by
      unfold pairing
      rw [← Finset.mul_sum, mul_assoc, ← quotMean_const_mul]
      congr 1
      unfold quotMean
      rw [← integral_finset_sum _ fun i _ ↦ (isContPeriodic_pairFun _ _ _).integrable_out]
      congr 1
      funext q
      simp only [h_term, Finset.mul_sum]
    rw [h_sum] at h_swap
    exact (mul_eq_zero.mp h_swap).resolve_left (mul_ne_zero (exp_ne_zero _) hc_ne)
  -- so that function vanishes, which is a linear relation among the `s i`
  have vanish (b x : V) : ∑ i, pairFun (t i) (s i) b x = 0 := by
    have h_per : IsContPeriodic L.toAddSubgroup fun x ↦ ∑ i, pairFun (t i) (s i) b x :=
      ⟨continuous_finset_sum _ fun i _ ↦ (isContPeriodic_pairFun (t i) (s i) b).1,
        fun l hl y ↦ Finset.sum_congr rfl fun i _ ↦
          (isContPeriodic_pairFun (t i) (s i) b).2 l hl y⟩
    have : Countable B.dualLattice := by
      have := ZLattice.module_free ℝ B.dualLattice
      have := ZLattice.module_finite ℝ B.dualLattice
      exact (Module.Free.chooseBasis ℤ B.dualLattice).equivFun.injective.countable
    exact hp.isDualFamily.eq_zero_of_quotMean_mul_eq_zero h_per (fun a _ ↦ coef_zero b a) x
  ext i y
  have relation : ∑ i, conj ((t i : V → ℂ) y) • s i = 0 := by
    refine Subtype.ext (funext fun z ↦ ?_)
    rw [Submodule.coe_sum, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    have h := vanish (z - y) y
    have h_factor (i : Fin n) : pairFun (t i) (s i) (z - y) y
        = (conj (exp (-(B y y / 2))) * exp (-(B y (z - y) + B y y / 2)))
          * (conj ((t i : V → ℂ) y) * (s i : V → ℂ) z) := by
      simp only [pairFun, thetaShift_apply, map_mul, map_zero, zero_add, sub_add_cancel]
      ring
    simp only [h_factor, ← Finset.mul_sum] at h
    refine (mul_eq_zero.mp h).resolve_left (mul_ne_zero ?_ (exp_ne_zero _))
    rw [← exp_conj]
    exact exp_ne_zero _
  simpa using Fintype.linearIndependent_iff.mp hs _ relation i

/-- The space of theta functions has finite dimension. -/
lemma IsAppellHumbert.finite_thetaSpace : Module.Finite ℂ (B.thetaSpace χ) := by
  obtain ⟨f, hf, hf_ne⟩ : ∃ f ∈ B.thetaSpace χ, f ≠ 0 := hB.exists_mem_thetaSpace_ne_zero
  have := hB.finite_dualLattice_quotient
  have h_indep : LinearIndependent ℂ ![(⟨f, hf⟩ : B.thetaSpace χ)] := by simpa using hf_ne
  obtain ⟨ψ, hψ⟩ := hB.exists_injective_to_dual_quotient h_indep
  have : Module.Finite ℂ (Fin 1 → B.thetaSpace χ) := .of_injective ψ hψ
  exact Module.Finite.of_surjective
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ B.thetaSpace χ) 0)
    (LinearMap.proj_surjective 0)

/-- The space of theta functions has positive dimension. -/
lemma IsAppellHumbert.finrank_thetaSpace_pos : 0 < finrank ℂ (B.thetaSpace χ) := by
  obtain ⟨f, hf, hf_ne⟩ : ∃ f ∈ B.thetaSpace χ, f ≠ 0 := hB.exists_mem_thetaSpace_ne_zero
  have := hB.finite_thetaSpace
  exact finrank_pos_iff_exists_ne_zero.mpr ⟨⟨f, hf⟩, by simpa using hf_ne⟩

/-! ### Finite Fourier analysis on `dual / L` -/

omit [IsFullRankLattice L] hp in
private lemma thetaShiftEnd_comp (a c : B.dualLattice) :
    hB.thetaShiftEnd a ∘ₗ hB.thetaShiftEnd c
      = exp (π * I * B.riemannForm a c) • hB.thetaShiftEnd (a + c) :=
  LinearMap.ext fun g ↦ Subtype.ext (hB.thetaShift_thetaShift (f := (g : V → ℂ)) (a : V) c)

omit [IsFullRankLattice L] hp in
private lemma thetaShiftEnd_neg_comp (a : B.dualLattice) :
    hB.thetaShiftEnd (-a) ∘ₗ hB.thetaShiftEnd a = LinearMap.id := by
  have h0 : hB.thetaShiftEnd 0 = LinearMap.id :=
    LinearMap.ext fun g ↦ Subtype.ext (thetaShift_zero (B := B) (f := (g : V → ℂ)))
  rw [thetaShiftEnd_comp, neg_add_cancel, h0, Submodule.coe_neg, map_neg, LinearMap.neg_apply,
    riemannForm_self, neg_zero, Complex.ofReal_zero, mul_zero, exp_zero, one_smul]

/-- A translation by a dual vector outside `L` has trace zero: it is conjugate to a non-trivial
multiple of itself. -/
private lemma trace_thetaShiftEnd_eq_zero (a : B.dualLattice) (ha : (a : V) ∉ L) :
    LinearMap.trace ℂ (B.thetaSpace χ) (hB.thetaShiftEnd a) = 0 := by
  have := hB.finite_thetaSpace
  obtain ⟨y, hy⟩ : ∃ y : B.dualLattice, (𝐞 (B.riemannForm a y) : ℂ) ≠ 1 := by
    by_contra! h
    exact ha (hp.isDualFamily.mem_of_forall_eq_one (a : V) h)
  have h_comm : hB.thetaShiftEnd a ∘ₗ hB.thetaShiftEnd y
      = (𝐞 (B.riemannForm a y) : ℂ) • (hB.thetaShiftEnd y ∘ₗ hB.thetaShiftEnd a) :=
    LinearMap.ext fun g ↦ Subtype.ext (hB.thetaShift_comm (f := (g : V → ℂ)) (a : V) y)
  have h_conj : hB.thetaShiftEnd (-y) ∘ₗ (hB.thetaShiftEnd a ∘ₗ hB.thetaShiftEnd y)
      = (𝐞 (B.riemannForm a y) : ℂ) • hB.thetaShiftEnd a := by
    rw [h_comm, LinearMap.comp_smul, ← LinearMap.comp_assoc, thetaShiftEnd_neg_comp,
      LinearMap.id_comp]
  have h_cyc : LinearMap.trace ℂ (B.thetaSpace χ)
        (hB.thetaShiftEnd (-y) ∘ₗ (hB.thetaShiftEnd a ∘ₗ hB.thetaShiftEnd y))
      = LinearMap.trace ℂ (B.thetaSpace χ) (hB.thetaShiftEnd a) := by
    have h_inv : hB.thetaShiftEnd y ∘ₗ hB.thetaShiftEnd (-y) = LinearMap.id := by
      have h := thetaShiftEnd_neg_comp (hB := hB) (-y)
      rwa [neg_neg] at h
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, h_inv, LinearMap.comp_id]
  rw [h_conj, map_smul, smul_eq_mul] at h_cyc
  have h : ((𝐞 (B.riemannForm a y) : ℂ) - 1) *
      LinearMap.trace ℂ (B.thetaSpace χ) (hB.thetaShiftEnd a) = 0 := by
    rw [sub_mul, one_mul, h_cyc, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.2 hy)

/-- The translations by representatives of `dual / L` are linearly independent: they are
orthogonal for the trace form. -/
lemma IsAppellHumbert.linearIndependent_thetaShiftEnd_out :
    LinearIndependent ℂ fun q : B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup ↦
      hB.thetaShiftEnd q.out := by
  have := hB.finite_thetaSpace
  have := hB.finite_dualLattice_quotient
  have := Fintype.ofFinite (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup)
  refine Fintype.linearIndependent_iff.mpr fun c hc q₀ ↦ ?_
  have h := congrArg (fun A : B.thetaSpace χ →ₗ[ℂ] B.thetaSpace χ ↦
    LinearMap.trace ℂ (B.thetaSpace χ) (hB.thetaShiftEnd (-q₀.out) ∘ₗ A)) hc
  simp only [LinearMap.comp_zero, map_zero] at h
  have h_sum : hB.thetaShiftEnd (-q₀.out) ∘ₗ (∑ q, c q • hB.thetaShiftEnd q.out)
      = ∑ q, c q • (hB.thetaShiftEnd (-q₀.out) ∘ₗ hB.thetaShiftEnd q.out) := by
    refine LinearMap.ext fun g ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
      map_smul]
  rw [h_sum, map_sum, Finset.sum_eq_single q₀] at h
  · rw [map_smul, thetaShiftEnd_neg_comp, LinearMap.trace_id, smul_eq_mul] at h
    refine (mul_eq_zero.mp h).resolve_right ?_
    exact_mod_cast hB.finrank_thetaSpace_pos.ne'
  · intro q _ hq
    have h_out : ((-q₀.out + q.out : B.dualLattice) : V) ∉ L := by
      intro h_mem
      apply hq
      have h_eq : (QuotientAddGroup.mk q₀.out :
            B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup)
          = QuotientAddGroup.mk q.out := QuotientAddGroup.eq.2 h_mem
      rw [out_eq', out_eq'] at h_eq
      exact h_eq.symm
    rw [map_smul, thetaShiftEnd_comp, map_smul, trace_thetaShiftEnd_eq_zero _ h_out, smul_zero,
      smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- `[dual : L] = dim End (thetaSpace)`: independence gives `≤`, the embedding of tuples `≥`. -/
lemma IsAppellHumbert.relIndex_dualLattice_eq_finrank_end :
    L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup =
      finrank ℂ (End ℂ (B.thetaSpace χ)) := by
  have := hB.finite_dualLattice_quotient
  have := Fintype.ofFinite (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup)
  have := hB.finite_thetaSpace
  have h_card : L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup =
      Fintype.card (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup) :=
    Nat.card_eq_fintype_card (α := B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup)
  rw [h_card]
  refine le_antisymm hB.linearIndependent_thetaShiftEnd_out.fintype_card_le_finrank ?_
  obtain ⟨ψ, hψ⟩ :=
    hB.exists_injective_to_dual_quotient (finBasis ℂ (B.thetaSpace χ)).linearIndependent
  have h := LinearMap.finrank_le_finrank_of_injective hψ
  rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    finrank_pi] at h
  exact (finrank_linearMap ℂ ℂ (B.thetaSpace χ) (B.thetaSpace χ)).trans_le h

/-- The translations by the dual lattice span all endomorphisms: the theta group acts
irreducibly. -/
lemma IsAppellHumbert.span_range_thetaShiftEnd_eq_top :
    span ℂ (Set.range hB.thetaShiftEnd) = ⊤ := by
  have := hB.finite_dualLattice_quotient
  have := Fintype.ofFinite (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup)
  have := hB.finite_thetaSpace
  have card_eq : Fintype.card (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup)
      = finrank ℂ (End ℂ (B.thetaSpace χ)) :=
    Nat.card_eq_fintype_card.symm.trans hB.relIndex_dualLattice_eq_finrank_end
  refine top_le_iff.mp ?_
  rw [← hB.linearIndependent_thetaShiftEnd_out.span_eq_top_of_card_eq_finrank' card_eq]
  exact span_mono (Set.range_subset_iff.mpr fun q ↦ ⟨q.out, rfl⟩)

/-- **Frobenius' dimension formula**: `(dim thetaSpace)² = [dual : L]`. -/
lemma IsAppellHumbert.finrank_thetaSpace_sq :
    finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup := by
  have := hB.finite_thetaSpace
  rw [hB.relIndex_dualLattice_eq_finrank_end, sq]
  exact (finrank_linearMap ℂ ℂ (B.thetaSpace χ) (B.thetaSpace χ)).symm

/-- Irreducibility, dimension formula and positivity together. -/
lemma IsAppellHumbert.finrank_sq_eq_relIndex :
    span ℂ (Set.range hB.thetaShiftEnd) = ⊤ ∧
    finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup ∧
    0 < finrank ℂ (B.thetaSpace χ) :=
  ⟨hB.span_range_thetaShiftEnd_eq_top, hB.finrank_thetaSpace_sq, hB.finrank_thetaSpace_pos⟩

/-- A space containing all dual translates of one nonzero theta function contains all theta
functions. -/
lemma IsAppellHumbert.thetaSpace_le_of_thetaShift_mem (hf : f ∈ B.thetaSpace χ) (h_ne : f ≠ 0)
    (S : Submodule ℂ (V → ℂ)) (hS : ∀ a ∈ B.dualLattice, B.thetaShift a f ∈ S) :
    B.thetaSpace χ ≤ S := by
  intro g hg
  have h_all (A : End ℂ (B.thetaSpace χ)) : ((A ⟨f, hf⟩ : B.thetaSpace χ) : V → ℂ) ∈ S := by
    have hA : A ∈ span ℂ (Set.range hB.thetaShiftEnd) := by
      rw [hB.span_range_thetaShiftEnd_eq_top]
      exact mem_top
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact hS a a.prop
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul c x _ hx => exact S.smul_mem c hx
  have hf_ne : (⟨f, hf⟩ : B.thetaSpace χ) ≠ 0 := fun h ↦ h_ne (congrArg Subtype.val h)
  obtain ⟨ℓ, hℓ⟩ := Projective.exists_dual_eq_one ℂ hf_ne
  have h := h_all (ℓ.smulRight ⟨g, hg⟩)
  rwa [LinearMap.smulRight_apply, hℓ, one_smul] at h

/-- Schur's lemma: an endomorphism commuting with all dual translations is a scalar. -/
lemma IsAppellHumbert.schur_lemma {Q : End ℂ (B.thetaSpace χ)}
    (h_comm : ∀ a : B.dualLattice, Commute (hB.thetaShiftEnd a) Q) :
    ∃ c : ℂ, Q = c • 1 := by
  -- `Q` commutes with the span of the translations, hence with every rank-one map
  have central (A : End ℂ (B.thetaSpace χ)) : Commute A Q := by
    have hA : A ∈ span ℂ (Set.range hB.thetaShiftEnd) := by
      rw [hB.span_range_thetaShiftEnd_eq_top]
      exact mem_top
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact h_comm a
    | zero => exact Commute.zero_left Q
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul c x _ hx => exact hx.smul_left c
  have := hB.finite_thetaSpace
  obtain ⟨v, hv⟩ := finrank_pos_iff_exists_ne_zero.mp hB.finrank_thetaSpace_pos
  obtain ⟨ℓ, hℓ⟩ := Projective.exists_dual_eq_one ℂ hv
  refine ⟨ℓ (Q v), LinearMap.ext fun w ↦ ?_⟩
  have h := LinearMap.congr_fun (central (ℓ.smulRight w)).eq v
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.smulRight_apply,
    LinearMap.smulRight_apply, hℓ, one_smul] at h
  rw [LinearMap.smul_apply, Module.End.one_apply]
  exact h.symm

/-- Some positive integer multiplies the dual lattice into `L`: the order of `dual / L`. -/
lemma IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice :
    ∃ N ≠ (0 : ℕ), ∀ a ∈ B.dualLattice, N • a ∈ L := by
  have := hB.finite_dualLattice_quotient
  refine ⟨Nat.card (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup),
    Nat.card_pos.ne', fun a ha ↦ ?_⟩
  exact (QuotientAddGroup.eq_zero_iff (N := (L.submoduleOf B.dualLattice).toAddSubgroup)
    (Nat.card (B.dualLattice ⧸ (L.submoduleOf B.dualLattice).toAddSubgroup)
      • (⟨a, ha⟩ : B.dualLattice))).1 (by rw [QuotientAddGroup.mk_nsmul]; exact card_nsmul_eq_zero')

end New

/-! ## Multiples of a positive type have no base point -/

section BasePointFree

open New ThetaTori thetaSpace Complex
open scoped Real

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L]
  {B : LatticeForm L} {χ : V → ℂ}

/-- Entire functions have no zero divisors. -/
lemma New.ThetaTori.eq_zero_of_differentiable_of_mul_eq_zero {f g : V → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : f * g = 0) (hf_ne : f ≠ 0) :
    g = 0 := by
  obtain ⟨z, hz⟩ : ∃ z : V, f z ≠ 0 := Function.ne_iff.mp hf_ne
  have h_near : g =ᶠ[nhds z] 0 := by
    filter_upwards [(hf z).continuousAt.eventually_ne hz] with w hw
    exact (mul_eq_zero.mp (congrFun h w)).resolve_left hw
  have h_an : AnalyticOnNhd ℂ g Set.univ :=
    fun w _ ↦ analyticAt_of_eventually_differentiableAt (.of_forall hg)
  funext w
  exact h_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    h_near (Set.mem_univ w)

/-- For `n ≥ 2` the theta functions of type `(nB, χⁿ)` have no common zero: use
`T_a(f^{n-1}) · T_{-(n-1)a} f` with `a` generic. -/
lemma New.IsAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero (hB : IsAppellHumbert B χ)
    [IsPosRiemann B] (z : V) (n : ℕ) (hn : n > 1) : ∃ f ∈ (n • B).thetaSpace (χ ^ n), f z ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  obtain ⟨f, hf, hf_ne⟩ : ∃ f ∈ B.thetaSpace χ, f ≠ 0 := hB.exists_mem_thetaSpace_ne_zero
  have hf_diff : Differentiable ℂ f := hf.1
  -- a point `a` with `f (z + a) ≠ 0` and `f (z - m a) ≠ 0`
  obtain ⟨a, ha1, ha2⟩ : ∃ a : V, f (z + a) ≠ 0 ∧ f (z + -(m : ℝ) • a) ≠ 0 := by
    by_contra! h
    have h1 : (fun a ↦ f (z + a)) ≠ 0 := by
      intro h0
      refine hf_ne (funext fun w ↦ ?_)
      have := congrFun h0 (w - z)
      simpa using this
    have h2 : (fun a ↦ f (z + -(m : ℝ) • a)) ≠ 0 := by
      intro h0
      refine hf_ne (funext fun w ↦ ?_)
      have h3 := congrFun h0 ((-(m : ℝ))⁻¹ • (w - z))
      simpa [smul_smul, mul_inv_cancel₀ (neg_ne_zero.2 hm), -neg_smul, -inv_neg] using h3
    refine h2 (eq_zero_of_differentiable_of_mul_eq_zero (f := fun a ↦ f (z + a)) (by fun_prop)
      (by fun_prop) (funext fun a ↦ ?_) h1)
    by_cases h3 : f (z + a) = 0
    · simp [h3]
    · simp only [Pi.mul_apply, Pi.zero_apply, h a h3, mul_zero]
  have h_mem := thetaSpace.mul
    (IsAppellHumbert.thetaShift_mem (thetaSpace.pow hf m) a)
    (hB.thetaShift_mem hf (-(m : ℝ) • a))
  refine ⟨thetaShift (m • B) a (f ^ m) * thetaShift B (-(m : ℝ) • a) f, ?_, ?_⟩
  · rw [succ_nsmul]
    refine ⟨h_mem.1, fun l hl w ↦ ?_⟩
    rw [h_mem.2 l hl w]
    congr 2
    have h_phase : (m • B).riemannPhase l a * B.riemannPhase l (-(m : ℝ) • a) = 1 := by
      have h_sum : (m • B).riemannForm l a + B.riemannForm l (-(m : ℝ) • a) = 0 := by
        simp only [map_nsmul, LinearMap.smul_apply, map_smul, nsmul_eq_mul, smul_eq_mul]
        ring
      simp only [RealComplexForm.riemannPhase]
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, h_sum, AddChar.map_zero_eq_one,
        Circle.coe_one]
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [mul_mul_mul_comm, h_phase, mul_one, pow_succ]
  · rw [Pi.mul_apply, thetaShift_apply, thetaShift_apply, Pi.pow_apply]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ ha1))
      (mul_ne_zero (exp_ne_zero _) ha2)

end BasePointFree

/-! ## The canonical multiplier and normalised translations -/

namespace New

open Complex Finset ThetaTori
open scoped Real

variable {V V' ι : Type} [FinComplexSpace V] [FinComplexSpace V']
  (B : RealComplexForm V) (b : V →L[ℂ] V) {L : Submodule ℤ V}

/-- The canonical multiplier `x ↦ exp(πi E(bx, x))`. -/
def ThetaTori.canonicalMultiplier (x : V) : ℂ := Complex.exp (Real.pi * I * B.riemannForm (b x) x)

/-- The twisted translation by `x` divided by the canonical multiplier. -/
def ThetaTori.normalizedShift (x : V) : (V → ℂ) →ₗ[ℂ] V → ℂ :=
  (canonicalMultiplier B b x)⁻¹ • B.thetaShift x

/-- Twisted translation of a product of pull-backs is the product of the translates. -/
lemma thetaShift_prod [Fintype ι] {B : ι → RealComplexForm V} {A : ι → V' →L[ℂ] V} {f : ι → V → ℂ}
    (u : V') :
    thetaShift (∑ i : ι, pullForm (A i) (B i)) u (∏ i : ι, f i ∘ A i) =
      ∏ i : ι, thetaShift (B i) (A i u) (f i) ∘ A i := by
  funext z
  have h (v w : V') : (∑ i : ι, pullForm (A i) (B i)) v w = ∑ i, B i (A i v) (A i w) := by
    simp only [_root_.sum_apply, pullForm_apply_apply]
  simp only [thetaShift_apply, Finset.prod_apply, Function.comp_apply, h, map_add]
  rw [Finset.prod_mul_distrib, ← exp_sum, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    Finset.sum_div]

variable {B : LatticeForm L} {b} {x y : V} {f : V → ℂ}

/-- The theta functions for the canonical multiplier are the entire functions fixed by the
normalised translations by `L`. -/
lemma ThetaTori.mem_thetaSpace_iff_normalizedShift :
    f ∈ B.thetaSpace (canonicalMultiplier B b) ↔
      Differentiable ℂ f ∧ ∀ l ∈ L, normalizedShift B b l f = f := by
  refine and_congr_right fun _ ↦ forall₂_congr fun l _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun z ↦ ?_
  have hμ : canonicalMultiplier B b l ≠ 0 := exp_ne_zero _
  have h_ne : (canonicalMultiplier B b l)⁻¹ * exp (-(B l z + B l l / 2)) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hμ) (exp_ne_zero _)
  have h_one : (canonicalMultiplier B b l)⁻¹ * exp (-(B l z + B l l / 2))
      * (canonicalMultiplier B b l * exp (B l z + B l l / 2) * f z) = f z := by
    have h := exp_ne_zero (B l z + B l l / 2)
    rw [exp_neg]
    field_simp
  have h_app : normalizedShift B b l f z
      = (canonicalMultiplier B b l)⁻¹ * exp (-(B l z + B l l / 2)) * f (z + l) := by
    rw [mul_assoc]
    rfl
  rw [h_app]
  exact ⟨fun h ↦ by rw [h]; exact h_one, fun h ↦ mul_left_cancel₀ h_ne (h.trans h_one.symm)⟩

/-- If `b + b* = 1` for `E`, `Re B` is symmetric and `E(bL, L) ⊂ ℤ`, the canonical multiplier gives
Appell–Humbert data. -/
lemma ThetaTori.isAppellHumbert_canonicalMultiplier
    (adj : ∀ u w : V, B.riemannForm (b u) w = B.riemannForm u w - B.riemannForm u (b w))
    (re_symm : ∀ u w : V, (B u w).re = (B w u).re)
    (h_int : ∀ l ∈ L, ∀ m ∈ L, ∃ n : ℤ, B.riemannForm (b l) m = n) :
    IsAppellHumbert B (canonicalMultiplier B b) := by
  refine ⟨re_symm, fun l _ ↦ ?_, fun l hl m hm ↦ ?_⟩
  · have h : (Real.pi : ℂ) * I * B.riemannForm (b l) l
        = ((π * B.riemannForm (b l) l : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [canonicalMultiplier, h, norm_exp_ofReal_mul_I]
  obtain ⟨n, hn⟩ := h_int l hl m hm
  have h_cross : B.riemannForm (b m) l = B.riemannForm m l + n := by
    rw [adj m l, riemannForm_swap (b l) m, hn, sub_neg_eq_add]
  have h_sum : B.riemannForm (b (l + m)) (l + m)
      = B.riemannForm (b l) l + B.riemannForm (b m) m + B.riemannForm m l + 2 * n := by
    simp only [map_add, LinearMap.add_apply]
    rw [h_cross, hn]
    ring
  have h_split : (Real.pi : ℂ) * I * B.riemannForm (b (l + m)) (l + m)
      = π * I * B.riemannForm (b l) l + π * I * B.riemannForm (b m) m
        + π * I * B.riemannForm m l + n * (2 * π * I) := by
    rw [h_sum]
    push_cast
    ring
  unfold canonicalMultiplier
  rw [h_split, exp_add, exp_add, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Heisenberg law: `N_x N_y = 𝐞(E(bx, y)) N_{x+y}` when `b + b* = 1`. -/
lemma IsAppellHumbert.normalizedShift_normalizedShift
    (adj : ∀ u w : V, B.riemannForm (b u) w = B.riemannForm u w - B.riemannForm u (b w))
    {χ : V → ℂ} (h : IsAppellHumbert B χ) :
    normalizedShift B b x (normalizedShift B b y f) =
      B.riemannPhase (b x) y • normalizedShift B b (x + y) f := by
  have h_cross : B.riemannForm (b y) x = B.riemannForm (b x) y - B.riemannForm x y := by
    rw [adj y x, riemannForm_swap x y, riemannForm_swap (b x) y]
    ring
  have h_sum : B.riemannForm (b (x + y)) (x + y) = B.riemannForm (b x) x + B.riemannForm (b y) y
      + 2 * B.riemannForm (b x) y - B.riemannForm x y := by
    simp only [map_add, LinearMap.add_apply]
    rw [h_cross]
    ring
  have h_mult : (canonicalMultiplier B b x)⁻¹ * (canonicalMultiplier B b y)⁻¹
        * exp (Real.pi * I * B.riemannForm x y)
      = B.riemannPhase (b x) y * (canonicalMultiplier B b (x + y))⁻¹ := by
    simp only [canonicalMultiplier, RealComplexForm.riemannPhase, coe_fourierChar_eq_exp,
      ← exp_neg, ← exp_add]
    congr 1
    rw [h_sum]
    push_cast
    ring
  simp only [normalizedShift, LinearMap.smul_apply, map_smul, smul_smul]
  rw [h.thetaShift_thetaShift x y, smul_smul, mul_comm (canonicalMultiplier B b y)⁻¹, h_mult]

end New

end
