import Lib.Adelic.Hecke.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Fixing Lebesgue and Haar measure: Gaussians on ℝⁿ, ℂⁿ and counting mod p^k

A translation-invariant volume is fixed by one integral. On ℝⁿ and ℂⁿ: `∫ e^{-π|x|²} = 1`.
On `ℤ_p`: total mass 1, and integrals of functions of `x mod p^k` are averages over `ZMod (p^k)`.
Integrals over compact or open subgroups are reduced to translation and finite sums.
-/

/-! ## One test integral determines a Haar measure -/

section HaarUnique

open MeasureTheory

lemma New.addHaar_eq_of_integral_eq_one {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {f : G → ℝ} (hν : ∫ x : G, f x ∂ν = 1) (hμ : ∫ x : G, f x ∂μ = 1) :
    μ = ν := by
  have h_prop : μ = μ.addHaarScalarFactor ν • ν := Measure.isAddLeftInvariant_eq_smul _ _
  have h_one : (μ.addHaarScalarFactor ν : ℝ) = 1 := by
    have h := congrArg (fun m : Measure G ↦ ∫ x, f x ∂m) h_prop
    simp only [integral_smul_nnreal_measure, hμ, hν, NNReal.smul_def, smul_eq_mul, mul_one] at h
    exact h.symm
  rw [h_prop, show μ.addHaarScalarFactor ν = 1 from NNReal.coe_eq_one.1 h_one, one_smul]

end HaarUnique

/-! ## Integrals over subgroups -/

section SubgroupIntegral

open MeasureTheory AddSubgroup Set

namespace New

variable {V X : Type*} [AddCommGroup V] [MeasurableSpace V] {ν : Measure V} [ν.IsAddLeftInvariant]
  {M L : AddSubgroup V} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [BorelSpace V]

lemma setIntegral_add_left_eq_self_of_mem (F : V → X) {m : V} (hm : m ∈ M) :
    ∫ x : V in M, F (m + x) ∂ν = ∫ x : V in M, F x ∂ν := by
  have h_pre : (fun x ↦ m + x) ⁻¹' (M : Set V) = M := by
    ext x
    exact M.add_mem_cancel_left hm
  have h := (measurePreserving_add_left ν m).setIntegral_preimage_emb
    (measurableEmbedding_addLeft m) F (M : Set V)
  rwa [h_pre] at h

open scoped Classical in
/-- Orthogonality: a character integrates over an open subgroup to its volume or to `0`. -/
lemma setIntegral_char (hM : IsOpen (M : Set V)) {χ : V → ℂ}
    (h_add : ∀ x y : V, χ (x + y) = χ x * χ y) :
    ∫ x : V in M, χ x ∂ν = if ∀ x ∈ M, χ x = 1 then (ν.real M : ℂ) else 0 := by
  split_ifs with h
  · have h1 : ∫ x : V in M, χ x ∂ν = ∫ _x : V in M, (1 : ℂ) ∂ν :=
      setIntegral_congr_fun hM.measurableSet h
    rw [h1, setIntegral_const, Complex.real_smul, mul_one]
  · push_neg at h
    obtain ⟨m, hm, hχ⟩ := h
    have h_rot : (χ m - 1) * ∫ x : V in M, χ x ∂ν = 0 := by
      have h_shift := setIntegral_add_left_eq_self_of_mem (ν := ν) χ hm
      simp_rw [h_add m] at h_shift
      rw [integral_const_mul] at h_shift
      rw [sub_mul, one_mul, h_shift, sub_self]
    exact (mul_eq_zero.1 h_rot).resolve_left (sub_ne_zero.2 hχ)

/-- A function constant on the cosets of the open subgroup `L` integrates over the compact `M` to
(volume of one coset) × (finite sum over the cosets). -/
lemma setIntegral_eq_finsum [IsFiniteMeasureOnCompacts ν] [CompleteSpace X] [T2Space V]
    (hM : IsCompact (M : Set V)) (hL : IsOpen (L : Set V)) {F : V → X}
    (hF : ∀ x y : M, -(x : V) + y ∈ L → F y = F x) :
    ∫ x : V in M, F x ∂ν = ν.real (L ∩ M) • ∑ᶠ q : M ⧸ L.addSubgroupOf M, F q.out := by
  classical
  have : Fintype (M ⧸ L.addSubgroupOf M) := fintypeOfIndexNeZero (hM.relIndex_ne_zero_add hL)
  -- The coset pieces of `M`.
  let P (q : M ⧸ L.addSubgroupOf M) : Set V := (fun x ↦ -(q.out : V) + x) ⁻¹' ((L : Set V) ∩ M)
  have h_mem (q : M ⧸ L.addSubgroupOf M) (x : V) :
      x ∈ P q ↔ -(q.out : V) + x ∈ L ∧ x ∈ M := by
    refine and_congr_right fun _ ↦ ?_
    exact M.add_mem_cancel_left (M.neg_mem q.out.2)
  have h_class (q : M ⧸ L.addSubgroupOf M) (x : M) (hx : (x : V) ∈ P q) :
      q = QuotientAddGroup.mk x := by
    conv_lhs => rw [← q.out_eq']
    refine QuotientAddGroup.eq.2 ?_
    exact mem_addSubgroupOf.2 ((h_mem q x).1 hx).1
  have h_union : (M : Set V) = ⋃ q, P q := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      let q : M ⧸ L.addSubgroupOf M := QuotientAddGroup.mk ⟨x, hx⟩
      refine ⟨q, (h_mem q x).2 ⟨?_, hx⟩⟩
      have h : (QuotientAddGroup.mk q.out : M ⧸ L.addSubgroupOf M)
          = QuotientAddGroup.mk ⟨x, hx⟩ := q.out_eq'
      exact mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h)
    · rintro ⟨q, hq⟩
      exact ((h_mem q x).1 hq).2
  have h_meas (q : M ⧸ L.addSubgroupOf M) : MeasurableSet (P q) :=
    (hL.measurableSet.inter hM.isClosed.measurableSet).preimage (measurable_const_add _)
  have h_disj : Pairwise (Function.onFun Disjoint P) := by
    intro q q' hne
    refine Set.disjoint_left.2 fun x hx hx' ↦ hne ?_
    have hxM : x ∈ M := ((h_mem q x).1 hx).2
    rw [h_class q ⟨x, hxM⟩ hx, h_class q' ⟨x, hxM⟩ hx']
  have h_const (q : M ⧸ L.addSubgroupOf M) : EqOn F (fun _ ↦ F q.out) (P q) := by
    intro x hx
    have h := (h_mem q x).1 hx
    exact hF q.out ⟨x, h.2⟩ h.1
  have h_fin (q : M ⧸ L.addSubgroupOf M) : ν (P q) ≠ ⊤ :=
    ((measure_mono fun x hx ↦ ((h_mem q x).1 hx).2).trans_lt hM.measure_lt_top).ne
  have h_int (q : M ⧸ L.addSubgroupOf M) : IntegrableOn F (P q) ν :=
    (integrableOn_const (h_fin q)).congr_fun (h_const q).symm (h_meas q)
  have h_vol (q : M ⧸ L.addSubgroupOf M) : ν.real (P q) = ν.real (L ∩ M) := by
    simp only [Measure.real, P, measure_preimage_add]
  have h_each (q : M ⧸ L.addSubgroupOf M) :
      ∫ x in P q, F x ∂ν = ν.real (L ∩ M) • F q.out := by
    rw [setIntegral_congr_fun (h_meas q) (h_const q), setIntegral_const, h_vol]
  conv_lhs => rw [h_union]
  rw [integral_iUnion_fintype h_meas h_disj h_int, finsum_eq_sum_of_fintype, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ h_each q

end New

end SubgroupIntegral

/-! ## The p-adic integers: integration is counting mod p^k -/

section PadicCounting

open MeasureTheory

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
  (μ : Measure ℤ_[p]) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]

lemma New.measurableSet_toZModPow_fibre (k : ℕ) (a : ZMod (p ^ k)) :
    MeasurableSet (PadicInt.toZModPow (p := p) k ⁻¹' {a}) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h0 : MeasurableSet (PadicInt.toZModPow (p := p) k ⁻¹' {0}) := by
    have h_ball : PadicInt.toZModPow (p := p) k ⁻¹' {0}
        = {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))} := by
      ext x
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq,
        PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    rw [h_ball]
    exact (isClosed_le continuous_norm continuous_const).measurableSet
  have h_shift : PadicInt.toZModPow (p := p) k ⁻¹' {a}
      = (fun x ↦ -(a.val : ℤ_[p]) + x) ⁻¹' (PadicInt.toZModPow (p := p) k ⁻¹' {0}) := by
    ext x
    simp [neg_add_eq_zero, eq_comm]
    rw [eq_comm (a := (0 : ZMod (p ^ k))), neg_add_eq_zero]
  rw [h_shift]
  exact h0.preimage (measurable_const_add _)

/-- Each residue class mod `p^k` has volume `p^{-k}`. -/
lemma New.measureReal_toZModPow_fibre (k : ℕ) (a : ZMod (p ^ k)) :
    μ.real (PadicInt.toZModPow (p := p) k ⁻¹' {a}) = ((p : ℝ) ^ k)⁻¹ := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h_same (b : ZMod (p ^ k)) : μ.real (PadicInt.toZModPow (p := p) k ⁻¹' {b})
      = μ.real (PadicInt.toZModPow (p := p) k ⁻¹' {0}) := by
    have h_shift : PadicInt.toZModPow (p := p) k ⁻¹' {b}
        = (fun x ↦ -(b.val : ℤ_[p]) + x) ⁻¹' (PadicInt.toZModPow (p := p) k ⁻¹' {0}) := by
      ext x
      simp [neg_add_eq_zero, eq_comm]
      rw [eq_comm (a := (0 : ZMod (p ^ k))), neg_add_eq_zero]
    rw [Measure.real, Measure.real, h_shift, measure_preimage_add]
  have h_total : ∑ b : ZMod (p ^ k), μ.real (PadicInt.toZModPow (p := p) k ⁻¹' {b}) = 1 := by
    rw [sum_measureReal_preimage_singleton Finset.univ
      (fun b _ ↦ New.measurableSet_toZModPow_fibre k b)]
    simp
  simp_rw [h_same] at h_total ⊢
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h_total
  push_cast at h_total
  exact eq_inv_of_mul_eq_one_right h_total

/-- The integral of a function of `x mod p^k` is its average over `ZMod (p^k)`. -/
lemma New.integral_padicInt_toZModPow (k : ℕ) [NeZero (p ^ k)] (F : ZMod (p ^ k) → ℂ) :
    ∫ x, F (PadicInt.toZModPow k x) ∂μ = ((p : ℂ) ^ k)⁻¹ * ∑ a, F a := by
  have hm : Measurable (PadicInt.toZModPow (p := p) k) :=
    measurable_to_countable' (New.measurableSet_toZModPow_fibre k)
  rw [← integral_map hm.aemeasurable (f := F) (Measurable.of_discrete.aestronglyMeasurable),
    integral_fintype .of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h : (μ.map (PadicInt.toZModPow (p := p) k)).real {a} = ((p : ℝ) ^ k)⁻¹ := by
    rw [map_measureReal_apply hm (MeasurableSet.singleton a), New.measureReal_toZModPow_fibre]
  rw [h, Complex.real_smul]
  push_cast
  ring

end PadicCounting

/-! ## Volumes normalised by a Gaussian integral -/

namespace New

open MeasureTheory Real GaussianFourier Finset Fintype

lemma lintegral_ofReal_eq_of_integral_eq {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {f : β → ℝ} {v : ℝ} (hv : ∫ x : β, f x ∂ν = v) (hv_ne : v ≠ 0) (hf : 0 ≤ᵐ[ν] f) :
    ∫⁻ x : β, ENNReal.ofReal (f x) ∂ν = ENNReal.ofReal v := by
  have h_int : Integrable f ν := by
    by_contra h
    exact hv_ne (hv ▸ integral_undef h)
  rw [← hv]
  exact (ofReal_integral_eq_lintegral_ofReal h_int hf).symm

lemma lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi {b r K : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hK : 0 < K) :
    ∫⁻ t : ℝ in Set.Ioi 0, ENNReal.ofReal (K * (t ^ (b - 1) * rexp (-(r * t)))) =
      ENNReal.ofReal (K * ((1 / r) ^ b * Gamma b)) := by
  have hΓ := Gamma_pos_of_pos hb
  refine lintegral_ofReal_eq_of_integral_eq ?_ (by positivity) ?_
  · rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hb hr]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) ↦ ?_)
    exact mul_nonneg hK.le (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le)

variable {V : Type} {W : Type} [MeasureSpace V] [MeasureSpace W]
  {q : V → ℝ} {q' : W → ℝ} {a b : ℝ} {ι : Type} [Fintype ι]
  [SigmaFinite (volume : Measure V)] [SFinite (volume : Measure W)]

/-- Gaussian normalisation: `∫ e^{-t q} = (π/t)^a` for all `t > 0`. -/
class HasGaussianIntegral (a : outParam ℝ) (q : outParam (V → ℝ)) : Prop where
  /-- For `t > 0`, the integral of `exp (-t * q x)` over `V` is `(π / t) ^ a`. -/
  integral_exp_eq {t : ℝ} : 0 < t → ∫ x : V, exp (-t * q x) = (π / t) ^ a

/-- `∫ (c + q)^{-s}` by writing `Γ(s) (c+q)^{-s} = ∫ t^{s-1} e^{-(c+q)t} dt` and swapping. -/
lemma lintegral_inv_add_rpow [h : HasGaussianIntegral a q] {s c : ℝ} (hc : 0 < c) (ha : a < s)
    (hq_nonneg : ∀ x : V, 0 ≤ q x) (hs : 0 < s) (hq : Measurable q := by fun_prop) :
    ∫⁻ x : V, ENNReal.ofReal ((c + q x)⁻¹ ^ s) =
      ENNReal.ofReal (π ^ a / Gamma s * ((1 / c) ^ (s - a) * Gamma (s - a))) := by
  have hΓ : 0 < Gamma s := Gamma_pos_of_pos hs
  have hπ : (0 : ℝ) < π ^ a / Gamma s := div_pos (rpow_pos_of_pos pi_pos _) hΓ
  have h_point (x : V) : ENNReal.ofReal ((c + q x)⁻¹ ^ s) =
      ∫⁻ t : ℝ in Set.Ioi 0,
        ENNReal.ofReal ((Gamma s)⁻¹ * (t ^ (s - 1) * rexp (-((c + q x) * t)))) := by
    have hcq : 0 < c + q x := add_pos_of_pos_of_nonneg hc (hq_nonneg x)
    rw [lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi hs hcq (inv_pos.2 hΓ), one_div,
      mul_comm (((c + q x)⁻¹) ^ s), inv_mul_cancel_left₀ hΓ.ne']
  have h_slice : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫⁻ x : V, ENNReal.ofReal ((Gamma s)⁻¹ * (t ^ (s - 1) * rexp (-((c + q x) * t)))) =
        ENNReal.ofReal (π ^ a / Gamma s * (t ^ (s - a - 1) * rexp (-(c * t)))) := by
    intro t (ht : 0 < t)
    have h_split (x : V) : (Gamma s)⁻¹ * (t ^ (s - 1) * rexp (-((c + q x) * t)))
        = ((Gamma s)⁻¹ * t ^ (s - 1) * rexp (-(c * t))) * rexp (-t * q x) := by
      rw [show -((c + q x) * t) = -(c * t) + -t * q x by ring, Real.exp_add]
      ring
    have h_gauss : ∫⁻ x : V, ENNReal.ofReal (rexp (-t * q x)) = ENNReal.ofReal ((π / t) ^ a) :=
      lintegral_ofReal_eq_of_integral_eq (h.integral_exp_eq ht)
        (rpow_pos_of_pos (div_pos pi_pos ht) _).ne' (.of_forall fun x ↦ (exp_pos _).le)
    have h_const : 0 ≤ (Gamma s)⁻¹ * t ^ (s - 1) * rexp (-(c * t)) :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 hΓ.le) (rpow_nonneg ht.le _)) (exp_pos _).le
    simp_rw [h_split, ENNReal.ofReal_mul h_const]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h_gauss, ← ENNReal.ofReal_mul h_const]
    congr 1
    rw [div_rpow pi_pos.le ht.le, show s - a - 1 = (s - 1) - a by ring, rpow_sub ht (s - 1) a]
    ring
  have h_meas : Measurable (Function.uncurry fun (x : V) (t : ℝ) ↦
      ENNReal.ofReal ((Gamma s)⁻¹ * (t ^ (s - 1) * rexp (-((c + q x) * t))))) := by
    unfold Function.uncurry
    fun_prop
  rw [lintegral_congr h_point, lintegral_lintegral_swap h_meas.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi h_slice,
    lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi (sub_pos.2 ha) hc hπ]

/-- `∫ e^{-t x²} dx = √(π/t)`. -/
instance : HasGaussianIntegral (1 / 2) fun x : ℝ ↦ x ^ 2 where
  integral_exp_eq {t} _ := (integral_gaussian t).trans (sqrt_eq_rpow _)

/-- On `ℂ = ℝ²`, `∫ e^{-t|z|²} = π/t`. -/
instance : HasGaussianIntegral 1 fun z : ℂ ↦ ‖z‖ ^ 2 where
  integral_exp_eq {t} ht := by
    rw [rpow_one, integral_rexp_neg_mul_sq_norm (V := ℂ) ht, Complex.finrank_real_complex]
    norm_num

/-- Independent variables multiply: exponents add. -/
instance [h : HasGaussianIntegral a q] [h' : HasGaussianIntegral b q'] :
    HasGaussianIntegral (a + b) fun x : V × W ↦ q x.1 + q' x.2 where
  integral_exp_eq {t} ht := by
    have h_split (x : V × W) : exp (-t * (q x.1 + q' x.2))
        = exp (-t * q x.1) * exp (-t * q' x.2) := by
      rw [mul_add, Real.exp_add]
    simp_rw [h_split]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun v ↦ exp (-t * q v)) (fun w ↦ exp (-t * q' w)),
      h.integral_exp_eq ht, h'.integral_exp_eq ht, ← rpow_add (div_pos pi_pos ht)]

/-- `n` independent copies. -/
instance HasGaussianIntegral.pi [h : HasGaussianIntegral a q] :
    HasGaussianIntegral (a * Fintype.card ι) fun x : ι → V ↦ ∑ i : ι, q (x i) where
  integral_exp_eq {t} ht := by
    have h_split (x : ι → V) : exp (-t * ∑ i, q (x i)) = ∏ i, exp (-t * q (x i)) := by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [h_split]
    rw [integral_fintype_prod_volume_eq_prod (fun _ : ι ↦ fun v : V ↦ exp (-t * q v)),
      Finset.prod_const, Finset.card_univ, h.integral_exp_eq ht,
      rpow_mul (div_pos pi_pos ht).le, rpow_natCast]

/-- Lebesgue measure on `ℝⁿ` gives the Gaussian `e^{-π|x|²}` total mass one. -/
lemma integral_gaussian_pi_eq_one (ι : Type) [Fintype ι] :
    ∫ x : ι → ℝ, rexp (-π * ∑ i, x i ^ 2) = 1 := by
  have h := (HasGaussianIntegral.pi (V := ℝ) (q := fun x : ℝ ↦ x ^ 2) (ι := ι)).integral_exp_eq
    pi_pos
  rwa [div_self pi_pos.ne', one_rpow] at h

/-- The same on `ℂⁿ`. -/
lemma integral_gaussian_complex_pi_eq_one (ι : Type) [Fintype ι] :
    ∫ x : ι → ℂ, rexp (-π * ∑ i, ‖x i‖ ^ 2) = 1 := by
  have h := (HasGaussianIntegral.pi (V := ℂ) (q := fun z : ℂ ↦ ‖z‖ ^ 2) (ι := ι)).integral_exp_eq
    pi_pos
  rwa [div_self pi_pos.ne', one_rpow] at h

/-- A Haar measure on `ℝⁿ` giving the Gaussian mass one is Lebesgue measure. -/
lemma eq_volume_of_gaussian {ι : Type} [Fintype ι] (μ : Measure (ι → ℝ)) [μ.IsAddHaarMeasure]
    (h : ∫ x, rexp (-π * ∑ i, x i ^ 2) ∂μ = 1) : μ = volume :=
  addHaar_eq_of_integral_eq_one (integral_gaussian_pi_eq_one ι) h

end New
