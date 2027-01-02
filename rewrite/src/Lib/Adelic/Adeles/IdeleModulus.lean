import Lib.ClassField.Places.Ideles
import Lib.Weil.DualPair.Kronecker

/-!
# The module of an idele as a volume scaling factor

Multiplication by an idele `a` stretches volume by `|a|`: by `‖z‖²` on each copy of `ℂ = ℝ²` (a
`2 × 2` determinant) and, at a finite place, by the index of `aO` in `O`, a count of residues. We
prove the product formula, compare the module with the index `New.genIndex`, compute the change of
volume under matrices, and show that the norm of an extension `L / K`, being the determinant of the
multiplication matrix, keeps the module.
-/

/-! ## The module and the product formula -/

section AdelicAbs

open NumberField Valued WithZero

namespace New

variable {E : Type*} [Field E] [NumberField E] {x : (𝔸 E)ˣ}

/-- The module of `x`: squared absolute values at the infinite places times absolute values at the
finite places. For totally complex `E` this is the idelic module. -/
noncomputable def ideleAbs : (𝔸 E)ˣ →* ℝ where
  toFun x := (∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2) *
    ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), ‖(x : 𝔸 E).2 w‖
  map_one' := by
    have h_inf : ∏ w : InfinitePlace E, ‖((1 : (𝔸 E)ˣ) : 𝔸 E).1 w‖ ^ 2 = 1 :=
      Finset.prod_eq_one fun w _ ↦ by
        change ‖(1 : ℂ)‖ ^ 2 = 1
        rw [norm_one, one_pow]
    have h_fin : ∏ᶠ w : FinPlace E, ‖((1 : (𝔸 E)ˣ) : 𝔸 E).2 w‖ = 1 :=
      finprod_eq_one_of_forall_eq_one fun w ↦ by
        change ‖(1 : LocField w)‖ = 1
        exact norm_one
    rw [h_inf, h_fin, one_mul]
  map_mul' x y := by
    have h_supp (z : (𝔸 E)ˣ) :
        Function.HasFiniteMulSupport fun w : FinPlace E ↦ ‖(z : 𝔸 E).2 w‖ := by
      refine (finite_setOf_valued_val_ne_one
        (Units.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) z)).subset fun w hw h1 ↦ hw ?_
      change ‖(z : 𝔸 E).2 w‖ = 1
      change Valued.v ((z : 𝔸 E).2 w) = 1 at h1
      simp [FinitePlace.norm_def, h1]
    have h_inf (w : InfinitePlace E) :
        ‖((x * y : (𝔸 E)ˣ) : 𝔸 E).1 w‖ = ‖(x : 𝔸 E).1 w‖ * ‖(y : 𝔸 E).1 w‖ := norm_mul _ _
    have h_fin (w : FinPlace E) :
        ‖((x * y : (𝔸 E)ˣ) : 𝔸 E).2 w‖ = ‖(x : 𝔸 E).2 w‖ * ‖(y : 𝔸 E).2 w‖ := norm_mul _ _
    simp only [h_inf, mul_pow, Finset.prod_mul_distrib]
    rw [finprod_congr h_fin, finprod_mul_distrib (h_supp x) (h_supp y), mul_mul_mul_comm]

lemma ideleAbs_apply (x : (𝔸 E)ˣ) :
    ideleAbs x =
      (∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2) * ∏ᶠ w : FinPlace E, ‖(x : 𝔸 E).2 w‖ := rfl

@[simp]
lemma ideleAbs_nonneg_and_ne_zero : 0 ≤ ideleAbs x ∧ ideleAbs x ≠ 0 := by
  have h : ideleAbs x * ideleAbs x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact ⟨mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    (finprod_nonneg fun _ ↦ norm_nonneg _), left_ne_zero_of_mul_eq_one h⟩

@[simp]
lemma ideleAbs_pos : 0 < ideleAbs x :=
  ideleAbs_nonneg_and_ne_zero.1.lt_of_ne ideleAbs_nonneg_and_ne_zero.2.symm

/-- A finite number of absolute value one: valuation one. -/
private lemma norm_eq_one_of_v {w : FinPlace E} {y : LocField w} (h : Valued.v y = 1) :
    ‖y‖ = 1 := by
  simp [FinitePlace.norm_def, h]

/-- Finite units do not change volume: only the infinite places count. -/
lemma ideleAbs_eq_prod_of_v_eq_one (hx_unit : ∀ w : FinPlace E, v ((x : 𝔸 E).2 w) = 1) :
    ideleAbs x = ∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2 := by
  rw [ideleAbs_apply, finprod_eq_one_of_forall_eq_one fun w ↦ norm_eq_one_of_v (hx_unit w),
    mul_one]

lemma ideleAbs_finIdeleIncl_eq_one {y : (𝔸f E)ˣ} (hy : y ∈ idelesUnitOff ∅) :
    ideleAbs (finIdeleIncl y) = 1 := by
  rw [ideleAbs_eq_prod_of_v_eq_one (x := finIdeleIncl y)
    fun w ↦ mem_idelesUnitOff.1 hy w (Set.notMem_empty w)]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  change ‖(1 : ℂ)‖ ^ 2 = 1
  rw [norm_one, one_pow]

/-- The module of a finite idele: the module of the idele with infinite coordinates `1`. -/
noncomputable def finIdeleAbs : (𝔸f E)ˣ →* ℝ := ideleAbs.comp finIdeleIncl

lemma finIdeleAbs_apply (x : (𝔸f E)ˣ) : finIdeleAbs x = ∏ᶠ w : FinPlace E, ‖x.val w‖ := by
  have h : ∏ w : InfinitePlace E, ‖((finIdeleIncl x : (𝔸 E)ˣ) : 𝔸 E).1 w‖ ^ 2 = 1 :=
    Finset.prod_eq_one fun w _ ↦ by
      change ‖(1 : ℂ)‖ ^ 2 = 1
      rw [norm_one, one_pow]
  rw [finIdeleAbs, MonoidHom.comp_apply, ideleAbs_apply, h, one_mul]
  rfl

/-- The module is continuous: its finite part is constant near `1`, its infinite part is a product
of squared absolute values. -/
@[fun_prop]
lemma continuous_ideleAbs : Continuous (ideleAbs (E := E)) := by
  have h_fin : Continuous (finIdeleAbs (E := E)) := by
    refine continuous_of_continuousAt_one _ ?_
    have h_near : ∀ᶠ y : (𝔸f E)ˣ in nhds 1, (1 : ℝ) = finIdeleAbs y := by
      filter_upwards [(isOpen_idelesUnitOff (K := E) ∅).mem_nhds (one_mem _)] with y hy
      exact (ideleAbs_finIdeleIncl_eq_one hy).symm
    exact (continuousAt_const (y := (1 : ℝ))).congr h_near
  have h_split : ⇑(ideleAbs (E := E)) = fun x ↦ (∏ w : InfinitePlace E, ‖(x : 𝔸 E).1 w‖ ^ 2) *
      finIdeleAbs (Units.map (MonoidHom.snd (InfinitePlace E → ℂ) (𝔸f E)) x) := by
    funext x
    rw [ideleAbs_apply, finIdeleAbs_apply]
    rfl
  rw [h_split]
  refine Continuous.mul (continuous_finsetProd _ fun w _ ↦ ?_)
    (h_fin.comp (Continuous.units_map _ continuous_snd))
  exact (((continuous_apply w).comp (continuous_fst.comp Units.continuous_val)).norm).pow 2

/-- The two indexings of the finite places give the same product. -/
lemma finprod_norm_algebraMap_apply (x : E) :
    ∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) x w‖ = ∏ᶠ w : FinitePlace E, w x :=
  finprod_eq_of_bijective FinitePlace.equivHeightOneSpectrum.symm (Equiv.bijective _)
    fun w ↦ (FinitePlace.equivHeightOneSpectrum_symm_apply w x).symm

/-- The product formula for a totally complex field. -/
lemma ideleAbs_toAdele [IsTotallyComplex E] [PlaceEmbedding E] (x : Eˣ) :
    ideleAbs (E := E) (x.map (toAdele (E := E))) = 1 := by
  have h_inf (w : InfinitePlace E) : ‖Φ w (x : E)‖ ^ 2 = w (x : E) ^ w.mult := by
    rw [IsTotallyComplex.mult_eq, ← InfinitePlace.apply, mk_Φ]
  change (∏ w : InfinitePlace E, ‖Φ w (x : E)‖ ^ 2) *
    ∏ᶠ w : FinPlace E, ‖algebraMap E (𝔸f E) (x : E) w‖ = 1
  rw [Finset.prod_congr rfl fun w _ ↦ h_inf w, finprod_norm_algebraMap_apply,
    prod_abs_eq_one x.ne_zero]

/-- `‖x‖ = q ^ k` where `v x = exp k`. -/
lemma norm_locField_eq_q_zpow {w : FinPlace E} {x : LocField w} (hx : x ≠ 0) :
    ‖x‖ = w.q ^ (v x).log := by
  have h : v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [FinitePlace.norm_def, ← WithZero.exp_log h]
  simp [WithZeroMulInt.toNNReal]

variable [IsCMField E]

/-- Conjugation permutes the places and keeps the absolute values. -/
@[simp]
lemma ideleAbs_star : ideleAbs (star x) = ideleAbs x := by
  have h_inf (w : InfinitePlace E) : ‖((star x : (𝔸 E)ˣ) : 𝔸 E).1 w‖ = ‖(x : 𝔸 E).1 w‖ :=
    norm_star ((x : 𝔸 E).1 w)
  have h_fin (w : FinPlace E) :
      ‖((star x : (𝔸 E)ˣ) : 𝔸 E).2 w‖ = ‖(x : 𝔸 E).2 (star w)‖ := by
    change ‖(star (x : 𝔸 E).2) w‖ = _
    have hv := v_star_apply (x : 𝔸 E).2 w
    by_cases h0 : (x : 𝔸 E).2 (star w) = 0
    · have h1 : (star (x : 𝔸 E).2) w = 0 := (Valuation.zero_iff _).1 (by rw [hv, h0, map_zero])
      rw [h1, h0, norm_zero, norm_zero]
    · have h1 : (star (x : 𝔸 E).2) w ≠ 0 := fun h ↦
        h0 ((Valuation.zero_iff _).1 (by rw [← hv, h, map_zero]))
      rw [norm_locField_eq_q_zpow h1, norm_locField_eq_q_zpow h0, hv, q_star]
  rw [ideleAbs_apply, ideleAbs_apply]
  exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ ↦ by rw [h_inf])
    (finprod_eq_of_bijective star star_involutive.bijective h_fin)

/-- Unitary ideles have module `1`, since `|x|² = |x̄ x|`. -/
lemma ideleAbs_eq_one_of_mem_unitary (hx : (x : 𝔸 E) ∈ unitary (𝔸 E)) : ideleAbs x = 1 := by
  have h_one : star x * x = 1 := Units.ext (Unitary.star_mul_self_of_mem hx)
  have h_sq : ideleAbs x * ideleAbs x = 1 := by
    have h := congrArg ideleAbs h_one
    rwa [map_mul, ideleAbs_star, map_one] at h
  nlinarith [ideleAbs_pos (x := x)]

end New

end AdelicAbs

/-! ## Volume scaling at finite places and on the adeles -/

section AdelicModulus

open NumberField MeasureTheory Matrix Measure WithZero Valued

namespace New

variable {E n : Type*} [Field E] [NumberField E] [Fintype n] [DecidableEq n] {w : FinPlace E}

/-- In the value group `ℤ`, being `≤ -1` and being `< 0` agree. -/
private lemma le_exp_neg_one_iff (t : WithZero (Multiplicative ℤ)) : t ≤ exp (-1) ↔ t < 1 := by
  rcases eq_or_ne t 0 with h | h
  · simp [h]
  · rw [← exp_log h, ← exp_zero, exp_le_exp, exp_lt_exp]
    omega

lemma v_uniformizer_inv_mul_le_one_iff {y : IsDedekindDomain.HeightOneSpectrum.adicCompletion E w} :
    v ((uniformizer w).val⁻¹ * y) ≤ 1 ↔ v y < 1 := by
  rw [map_mul, map_inv₀, v_uniformizer, ← WithZero.exp_neg, neg_neg,
    ← le_exp_neg_one_iff (v y)]
  rcases eq_or_ne (v y) 0 with h | h
  · simp [h]
  · rw [← exp_log h, ← exp_add, ← exp_zero, exp_le_exp, exp_le_exp]
    omega

/-- A character taking the value `q` on all uniformisers is `‖·‖⁻¹`: it is trivial on units (a unit
times a uniformiser is a uniformiser), and `x` is a unit times a power of one uniformiser. -/
lemma eq_norm_inv_of_uniformizer (χ : (LocField w)ˣ →* ℝ)
    (hχ : ∀ {x : (LocField w)ˣ}, v x.val = exp (-1) → χ x = w.q) {x : (LocField w)ˣ} :
    χ x = ‖x.val‖⁻¹ := by
  have hπ : v (uniformizer w).val = exp (-1) := v_uniformizer w
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v x.val = exp k :=
    ⟨_, (exp_log ((Valuation.ne_zero_iff _).2 x.ne_zero)).symm⟩
  have hu : v (x * uniformizer w ^ k).val = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hk, hπ,
      ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have h_unit : χ (x * uniformizer w ^ k) = 1 := by
    have h := hχ (x := uniformizer w * (x * uniformizer w ^ k))
      (by rw [Units.val_mul, map_mul, hπ, hu, mul_one])
    rw [map_mul, hχ hπ] at h
    have hq : (w.q : ℝ) ≠ 0 := by exact_mod_cast w.q_ne_zero
    exact mul_left_cancel₀ hq (h.trans (mul_one _).symm)
  rw [map_mul, map_zpow, hχ hπ] at h_unit
  rw [norm_locField_eq_q_zpow x.ne_zero, hk, log_exp]
  exact eq_inv_of_mul_eq_one_left h_unit

/-- Of `a w` and `b w` keep the one of larger valuation: the result generates both. -/
lemma isValuationPair_Ô : IsValuationPair (Ô E) := by
  intro a b
  set e : 𝔸f E := idem {w : FinPlace E | v (a w) < v (b w)} with he
  have hc (w : FinPlace E) : (a - e * (a - b)) w = if v (a w) < v (b w) then b w else a w := by
    rw [finAdele_sub_apply, finAdele_mul_apply, finAdele_sub_apply, he, idem_apply]
    split_ifs with h h' h'
    · rw [one_mul, sub_sub_cancel]
    · exact absurd h h'
    · exact absurd h' h
    · rw [zero_mul, sub_zero]
  have h_mem (d : 𝔸f E) (h : ∀ w : FinPlace E, v (d w) ≤ v ((a - e * (a - b)) w)) :
      d ∈ Ô E ∙ (a - e * (a - b)) := by
    obtain ⟨z, hz, hd⟩ := exists_eq_mul_iff_v_le.2 h
    refine Submodule.mem_span_singleton.2 ⟨⟨z, hz⟩, ?_⟩
    change z * (a - e * (a - b)) = d
    rw [mul_comm]
    exact hd.symm
  refine ⟨⟨e, idem_mem_Ô _⟩, idem_mul_self _, sup_le ?_ ?_⟩ <;>
    rw [Submodule.span_singleton_le_iff_mem] <;> refine h_mem _ fun w ↦ ?_ <;>
    rw [hc] <;> split_ifs with h
  exacts [h.le, le_rfl, le_rfl, le_of_not_gt h]

instance [IsCMField E] : IsStarStable (Ô E) := ⟨star_mem_Ô⟩

/-! ### The product formula for the finite part and one-place ideles -/

/-- `|x|_fin = |N x|⁻¹`, from the product over all places being `1`. -/
@[simp]
lemma finIdeleAbs_principalIdele (x : Eˣ) :
    finIdeleAbs (principalIdele (x : Eˣ)) = |Algebra.norm ℚ x.val|⁻¹ := by
  have h := prod_abs_eq_one x.ne_zero
  rw [InfinitePlace.prod_eq_abs_norm, ← finprod_norm_algebraMap_apply, Rat.cast_abs] at h
  rw [finIdeleAbs_apply]
  exact eq_inv_of_mul_eq_one_right h

@[simp]
lemma finIdeleAbs_locIdele (x : (LocField w)ˣ) : finIdeleAbs (locIdele w x) = ‖x.val‖ := by
  rw [finIdeleAbs_apply, finprod_eq_single _ w fun u hu ↦ by
    rw [locIdele_apply_of_ne hu, norm_one], locIdele_apply_self]

/-! ### The index as a count of residues -/

lemma reduceAt_surjective (w : FinPlace E) : Function.Surjective (reduceAt w) := by
  refine Function.Surjective.of_comp (g := algebraMap (𝓞 E) (Ô E)) fun y ↦ ?_
  obtain ⟨a, ha⟩ := algebraMap_ResField_surjective w y
  exact ⟨a, (reduceAt_algebraMap w a).trans ha⟩

/-- For a uniformiser at `w`, `[Ô : a Ô]` counts the residues modulo `w`. -/
lemma genIndex_locIdele_of_v_eq_exp_neg_one {x : (LocField w)ˣ} (hx : v x.val = exp (-1)) :
    genIndex (locIdele w x).val = w.q := by
  have h_at : (locIdele w x).val w = x.val := locIdele_apply_self w x
  have h_off (u : FinPlace E) (hu : u ≠ w) : (locIdele w x).val u = 1 :=
    locIdele_apply_of_ne hu x
  have h_int : (locIdele w x).val ∈ Ô E := mem_Ô.2 fun u ↦ by
    by_cases hu : u = w
    · subst hu
      rw [h_at, hx]
      exact ((le_exp_neg_one_iff _).1 le_rfl).le
    · rw [h_off u hu, map_one]
  have h_ker : RingHom.ker (reduceAt w) = Ideal.span {(⟨(locIdele w x).val, h_int⟩ : Ô E)} := by
    ext y
    rw [RingHom.mem_ker, reduceAt_eq_zero, Ideal.mem_span_singleton]
    constructor
    · intro hy
      obtain ⟨z, hz, h⟩ : ∃ z ∈ Ô E, y.val = (locIdele w x).val * z := by
        refine exists_eq_mul_iff_v_le.2 fun u ↦ ?_
        by_cases hu : u = w
        · subst hu
          rw [h_at, hx]
          exact (le_exp_neg_one_iff _).2 hy
        · rw [h_off u hu, map_one]
          exact mem_Ô.1 y.2 u
      exact ⟨⟨z, hz⟩, Subtype.ext h⟩
    · rintro ⟨z, rfl⟩
      change v ((locIdele w x).val w * z.val w) < 1
      rw [map_mul, h_at, hx]
      exact (le_exp_neg_one_iff _).1 (mul_le_of_le_one_right zero_le' (mem_Ô.1 z.2 w))
  rw [genIndex_eq_card isOpen_Ô isCompact_Ô h_int (Units.isUnit _), ← h_ker,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (reduceAt_surjective w)).toEquiv,
    card_ResField]

/-- The index is the inverse of the module: an idele is a unit idele times finitely many one-place
ideles, and both sides are multiplicative. -/
lemma genIndex_eq_inv_finIdeleAbs (a : (𝔸f E)ˣ) : genIndex a.val = (finIdeleAbs a)⁻¹ := by
  classical
  let f : (𝔸f E)ˣ →* ℝ := genIndex.toMonoidHom.comp (Units.coeHom (𝔸f E)) * finIdeleAbs
  have hf (c : (𝔸f E)ˣ) : f c = genIndex c.val * finIdeleAbs c := rfl
  set T := (finite_setOf_valued_val_ne_one a).toFinset with hT
  set b : (𝔸f E)ˣ := ∏ w ∈ T, locIdele w (ideleAt w a) with hb
  have h_coord (w : FinPlace E) : ideleAt w b = if w ∈ T then ideleAt w a else 1 := by
    rw [hb, map_prod]
    split_ifs with h
    · exact (Finset.prod_eq_single w (fun u _ hu ↦ ideleAt_locIdele_of_ne hu.symm _)
        (absurd h)).trans (ideleAt_locIdele w _)
    · exact Finset.prod_eq_one fun u hu ↦
        ideleAt_locIdele_of_ne (fun e : w = u ↦ h (e ▸ hu)) _
  have h_units : a / b ∈ idelesUnitOff (K := E) ∅ := fun w _ ↦ by
    change Valued.v ((ideleAt w (a / b)).val) = 1
    rw [map_div, h_coord]
    split_ifs with h
    · rw [div_self', Units.val_one, map_one]
    · rw [div_one]
      exact by_contra fun hne ↦ h ((finite_setOf_valued_val_ne_one a).mem_toFinset.2 hne)
  have h_unit_part : f (a / b) = 1 := by
    have hv : ∀ w : FinPlace E, v ((a / b).val w) = 1 := fun w ↦
      mem_idelesUnitOff.1 h_units w (Set.notMem_empty w)
    have h_int : (a / b).val ∈ Ô E := mem_Ô.2 fun w ↦ (hv w).le
    have h_index : genIndex (a / b).val = 1 := by
      have h_unit : IsUnit (⟨(a / b).val, h_int⟩ : Ô E) := isUnit_Ô.2 hv
      have : Subsingleton (Ô E ⧸ (⊤ : Ideal (Ô E))) := Ideal.Quotient.subsingleton_iff.2 rfl
      rw [genIndex_eq_card isOpen_Ô isCompact_Ô h_int (Units.isUnit _),
        Ideal.span_singleton_eq_top.2 h_unit, Nat.card_of_subsingleton 0, Nat.cast_one]
    have h_abs : finIdeleAbs (a / b) = 1 := ideleAbs_finIdeleIncl_eq_one h_units
    rw [hf, h_index, h_abs, mul_one]
  have h_local (w : FinPlace E) (x : (LocField w)ˣ) : f (locIdele w x) = 1 := by
    have h : genIndex (locIdele w x).val = ‖x.val‖⁻¹ :=
      eq_norm_inv_of_uniformizer
        ((genIndex.toMonoidHom.comp (Units.coeHom (𝔸f E))).comp (locIdele w))
        genIndex_locIdele_of_v_eq_exp_neg_one
    rw [hf, h, finIdeleAbs_locIdele]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 x.ne_zero)
  have h_all : f a = 1 := by
    rw [← div_mul_cancel a b, map_mul, h_unit_part, one_mul, hb, map_prod]
    exact Finset.prod_eq_one fun w _ ↦ h_local w _
  exact eq_inv_of_mul_eq_one_left h_all

/-- The same at one place. -/
lemma genIndex_eq_inv_norm (a : (LocField w)ˣ) : genIndex a.val = ‖a.val‖⁻¹ := by
  refine eq_norm_inv_of_uniformizer (genIndex.toMonoidHom.comp (Units.coeHom _)) fun {x} hx ↦ ?_
  change genIndex x.val = w.q
  have hx_int : x.val ∈ LocInt w := by
    rw [mem_LocInt, hx]
    exact ((le_exp_neg_one_iff _).1 le_rfl).le
  have h_max : Ideal.span {(⟨x.val, hx_int⟩ : LocInt w)} = IsLocalRing.maximalIdeal (LocInt w) := by
    ext y
    have h_mem : y ∈ IsLocalRing.maximalIdeal (LocInt w) ↔ v (y : LocField w) < 1 :=
      Valuation.mem_maximalIdeal_iff _
    rw [h_mem, Ideal.mem_span_singleton, ← le_exp_neg_one_iff, ← hx]
    constructor
    · rintro ⟨z, rfl⟩
      change v (x.val * (z : LocField w)) ≤ v x.val
      rw [map_mul]
      exact mul_le_of_le_one_right zero_le' (mem_LocInt.1 z.2)
    · intro hy
      have hz : (y : LocField w) / x.val ∈ LocInt w := by
        rw [mem_LocInt, map_div₀]
        exact div_le_one_of_le₀ hy zero_le'
      exact ⟨⟨_, hz⟩, Subtype.ext (mul_div_cancel₀ _ x.ne_zero).symm⟩
  calc genIndex x.val = Nat.card (LocInt w ⧸ Ideal.span {(⟨x.val, hx_int⟩ : LocInt w)}) :=
      genIndex_eq_card (Valued.isOpen_valuationSubring _) (isCompact_LocInt w) hx_int x.isUnit
    _ = Nat.card (LocInt w ⧸ IsLocalRing.maximalIdeal (LocInt w)) := by rw [h_max]
    _ = w.q := Nat.cast_inj.2 (card_ResField w)

/-! ### Matrices -/

/-- `x ↦ a x` divides Haar measure on `(𝔸f)ⁿ` by `|det a|`. -/
lemma map_mulVec_haar_finAdele (μ : Measure (n → 𝔸f E)) [IsAddHaarMeasure μ] (a : GL n (𝔸f E)) :
    μ.map (fun x : n → 𝔸f E ↦ a.val *ᵥ x) = ENNReal.ofReal (finIdeleAbs a.det)⁻¹ • μ := by
  have h_det : (distribHaarChar (n → 𝔸f E) a : ℝ)⁻¹ = (finIdeleAbs a.det)⁻¹ :=
    (inv_distribHaarChar_GL_eq_genIndex_det isOpen_Ô isCompact_Ô isValuationPair_Ô a).trans
      (genIndex_eq_inv_finIdeleAbs a.det)
  rw [← h_det]
  exact map_smul_eq_inv_distribHaarChar_smul a

/-- The real norm of a tuple of complex numbers is the product of the `‖z i‖²`: multiplication is
block diagonal with `2 × 2` blocks. -/
private lemma algebraNorm_complex_tuple {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    Algebra.norm ℝ z = ∏ i, ‖z i‖ ^ 2 := by
  have h : Algebra.lmul ℝ (ι → ℂ) z =
      LinearMap.pi fun i ↦ (Algebra.lmul ℝ ℂ (z i)) ∘ₗ LinearMap.proj i := rfl
  rw [Algebra.norm_apply, h, LinearMap.det_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- `x ↦ a x` divides the volume on `𝔸ⁿ` by `|det a|`: a determinant at infinity, an index at the
finite places. -/
lemma volume_map_mulVec_adele (a : GL n (𝔸 E)) :
    volume.map (fun x : n → 𝔸 E ↦ a.val *ᵥ x) = ENNReal.ofReal (ideleAbs a.det)⁻¹ • volume := by
  let AInf : Matrix n n (InfinitePlace E → ℂ) := a.val.map (RingHom.fst _ (𝔸f E))
  let AFin : GL n (𝔸f E) :=
    Matrix.GeneralLinearGroup.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) a
  let f : (n → InfinitePlace E → ℂ) →ₗ[ℝ] (n → InfinitePlace E → ℂ) :=
    (toLin' AInf).restrictScalars ℝ
  set rInf : ℝ := ∏ w : InfinitePlace E, ‖(a.val.det).1 w‖ ^ 2 with hrInf
  have h_det : LinearMap.det f = rInf := by
    have h : AInf.det = a.val.det.1 := (RingHom.map_det (RingHom.fst _ (𝔸f E)) a.val).symm
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', h, algebraNorm_complex_tuple]
  have h_split : ideleAbs a.det = rInf * finIdeleAbs AFin.det := by
    have h : AFin.det.val = a.val.det.2 :=
      (RingHom.map_det (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) a.val).symm
    rw [ideleAbs_apply, finIdeleAbs_apply, h]
    rfl
  have h_ne : rInf ≠ 0 := left_ne_zero_of_mul (h_split ▸ (ideleAbs_pos (x := a.det)).ne')
  have h_nonneg : 0 ≤ rInf := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have h_inf : volume.map f = ENNReal.ofReal rInf⁻¹ • volume := by
    rw [map_linearMap_addHaar_eq_smul_addHaar volume (h_det ▸ h_ne), h_det,
      abs_of_nonneg (inv_nonneg.2 h_nonneg)]
  have h_fin : volume.map (AFin.val *ᵥ ·) =
      ENNReal.ofReal (finIdeleAbs AFin.det)⁻¹ • volume :=
    map_mulVec_haar_finAdele volume AFin
  have h_prod : MeasurePreserving (Prod.map f (AFin.val *ᵥ ·)) (volume.prod volume)
      ((ENNReal.ofReal rInf⁻¹ • volume).prod
        (ENNReal.ofReal (finIdeleAbs AFin.det)⁻¹ • volume)) :=
    .prod ⟨f.continuous_of_finiteDimensional.measurable, h_inf⟩ ⟨by fun_prop, h_fin⟩
  let split : (n → 𝔸 E) ≃ₜ+ (n → InfinitePlace E → ℂ) × (n → 𝔸f E) :=
    { toEquiv := Equiv.arrowProdEquivProdArrow _ _ _
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)).prodMk
        (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i))
      continuous_invFun := continuous_pi fun i ↦
        ((continuous_apply i).comp continuous_fst).prodMk
          ((continuous_apply i).comp continuous_snd) }
  refine map_addHaar_eq_smul_of_semiconj _ split (fun x ↦ ?_) h_prod.measurable
    (h_prod.map_eq.trans ?_)
  · exact Prod.ext (funext fun _ ↦ Prod.fst_sum) (funext fun _ ↦ Prod.snd_sum)
  · rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.2 h_nonneg), ← mul_inv, ← h_split]
    rfl

@[simp]
lemma det_star [IsCMField E] (a : GL n (𝔸 E)) : (star a).det = star a.det :=
  Units.ext (Matrix.det_conjTranspose a.val)

/-- `x ↦ a x b` on columns, with `b` a `1 × 1` matrix `β`, is multiplication by the matrix `β a`. -/
lemma volume_map_mul_mul_adele (a : GL n (𝔸 E)) (b : GL Unit (𝔸 E)) :
    volume.map (fun x : Matrix n Unit (𝔸 E) ↦ a.val * x * b.val) =
      ENNReal.ofReal (ideleAbs (b.det ^ Fintype.card n * a.det))⁻¹ • volume := by
  set β : 𝔸 E := b.val () () with hβ
  have hβ_unit : IsUnit β := by
    have h : (b.val * (b⁻¹).val) () () = 1 := by rw [b.mul_inv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Fintype.sum_unique] at h
    exact IsUnit.of_mul_eq_one _ h
  let c : GL n (𝔸 E) := Units.map (Matrix.scalar n).toMonoidHom hβ_unit.unit * a
  have h_det : c.det = b.det ^ Fintype.card n * a.det := by
    have hb : b.det = hβ_unit.unit := Units.ext (Matrix.det_unique b.val)
    refine Units.ext ?_
    change (Matrix.scalar n β * a.val).det = (b.det.val) ^ Fintype.card n * a.val.det
    rw [Matrix.det_mul, hb]
    congr 1
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
    rfl
  let e : Matrix n Unit (𝔸 E) ≃ₜ+ (n → 𝔸 E) :=
    { toFun := fun x i ↦ x i ()
      invFun := fun y ↦ Matrix.of fun i _ ↦ y i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦ (continuous_apply ()).comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i ↦ continuous_pi fun _ ↦ continuous_apply i }
  have h_semiconj (x : Matrix n Unit (𝔸 E)) : e (a.val * x * b.val) = c.val *ᵥ e x := by
    have hc : c.val = Matrix.scalar n β * a.val := rfl
    rw [hc, ← mulVec_mulVec]
    funext i
    rw [Matrix.scalar_apply, mulVec_diagonal]
    change (a.val * x * b.val) i () = β * (a.val * x) i ()
    rw [Matrix.mul_apply, Fintype.sum_unique, mul_comm]
    rfl
  rw [← h_det]
  exact map_addHaar_eq_smul_of_semiconj _ e h_semiconj (by fun_prop) (volume_map_mulVec_adele c)

end New

end AdelicModulus

/-! ## The index of a field element -/

section IndexOfRationals

variable {E : Type*} [Field E] [NumberField E]

@[simp]
lemma New.genIndex_algebraMap (x : E) : genIndex (x : 𝔸f E) = |↑(Algebra.norm ℚ x)| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [genIndex.map_nonunit]
  · have h := genIndex_eq_inv_finIdeleAbs (principalIdele (Units.mk0 x hx))
    rw [finIdeleAbs_principalIdele, inv_inv] at h
    exact h

/-- `[Ô : k Ô] = (k ^ r)²` with `r` the number of infinite places. -/
lemma New.genIndex_natCast [NumberField.IsCMField E]
    (k : ℕ) : genIndex (k : 𝔸f E) = (k ^ Core.numInfPlaces E) ^ 2 := by
  have hk : (k : E) = algebraMap ℚ E k := (map_natCast _ k).symm
  rw [← map_natCast (algebraMap E (𝔸f E)) k, genIndex_algebraMap, hk, Algebra.norm_algebraMap,
    finrank_eq_two_mul_card_infinitePlace E, ← pow_mul, mul_comm (Core.numInfPlaces E)]
  push_cast
  exact abs_of_nonneg (by positivity)

end IndexOfRationals

/-! ## The norm of finite adeles: the determinant of multiplication -/

section AdeleNorm

open Module Algebra NumberField

namespace New

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

instance : Free (𝔸f K) (𝔸f L) := .of_basis (adeleBasis (finBasis K L))

instance : Module.Finite (𝔸f K) (𝔸f L) := .of_basis (adeleBasis (finBasis K L))

/-- The norm of finite adeles. -/
noncomputable abbrev adeleNorm : 𝔸f L →* 𝔸f K := Algebra.norm (S := 𝔸f L) (𝔸f K)

section Coordinates

variable {ι : Type*} [Fintype ι] (b : Basis ι K L)

private lemma adeleBasis_equivFun_symm (c : ι → 𝔸f K) :
    (adeleBasis b).equivFun.symm c = adeleCombination b c := by
  rw [adeleBasis, Basis.equivFun_ofEquivFun]
  rfl

/-- The coordinates of an element of `L` are its coordinates over `K`. -/
private lemma adeleBasis_equivFun_coe (z : L) :
    (adeleBasis b).equivFun (z : 𝔸f L) = fun i ↦ (b.repr z i : 𝔸f K) := by
  refine (adeleBasis b).equivFun.symm.injective ?_
  rw [LinearEquiv.symm_apply_apply, adeleBasis_equivFun_symm]
  exact (adeleCombination_repr b z).symm

private lemma adeleBasis_apply (j : ι) : adeleBasis b j = ((b j : L) : 𝔸f L) := by
  classical
  have h : adeleBasis b j = (adeleBasis b).equivFun.symm (Pi.single j 1) := by
    rw [Basis.equivFun_symm_apply, Finset.sum_eq_single j
      (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, zero_smul])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same, one_smul]
  rw [h, adeleBasis_equivFun_symm, Fintype.linearCombination_apply_single, one_smul]
  rfl

private lemma continuous_adeleBasis_equivFun :
    Continuous fun z : 𝔸f L ↦ (adeleBasis b).equivFun z := by
  let h := (isHomeomorph_adeleCombination b).homeomorph (adeleCombination b)
  have h_eq : (fun z : 𝔸f L ↦ (adeleBasis b).equivFun z) = h.symm := by
    funext z
    apply h.injective
    rw [h.apply_symm_apply]
    change adeleCombination b ((adeleBasis b).equivFun z) = z
    rw [← adeleBasis_equivFun_symm, LinearEquiv.symm_apply_apply]
  rw [h_eq]
  exact h.symm.continuous

end Coordinates

/-- The norm is continuous: a determinant whose entries are coordinates of `x β_j`. -/
@[fun_prop]
lemma continuous_adeleNorm : Continuous (adeleNorm K L) := by
  set β := adeleBasis (finBasis K L) with hβ
  have h : ⇑(adeleNorm K L) = fun x ↦ (Matrix.of fun i j ↦ β.equivFun (x * β j) i).det := by
    funext x
    rw [Algebra.norm_eq_matrix_det β]
    congr 1
    ext i j
    rw [leftMulMatrix_eq_repr_mul]
    rfl
  rw [h]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  exact (continuous_apply i).comp
    ((continuous_adeleBasis_equivFun K L _).comp (continuous_mul_const _))

/-- On `L` the norm is the field norm: both are the determinant of the same matrix. -/
@[simp]
lemma adeleNorm_algebraMap (x : L) : adeleNorm K L x = Algebra.norm K x := by
  let b : Basis (Fin (finrank K L)) K L := finBasis K L
  rw [Algebra.norm_eq_matrix_det (adeleBasis b), Algebra.norm_eq_matrix_det b, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, leftMulMatrix_eq_repr_mul,
    leftMulMatrix_eq_repr_mul, adeleBasis_apply, ← map_mul]
  exact congrFun (adeleBasis_equivFun_coe K L b (x * b j)) i

/-- A scalar has norm `a ^ [L : K]`. -/
lemma adeleNorm_finAdeleIncl (a : 𝔸f K) :
    adeleNorm K L (finAdeleIncl K L a) = a ^ finrank K L := by
  have h : adeleNorm K L (algebraMap (𝔸f K) (𝔸f L) a) = a ^ finrank (𝔸f K) (𝔸f L) :=
    Algebra.norm_algebraMap a
  rw [finrank_eq_card_basis (adeleBasis (finBasis K L)), Fintype.card_fin] at h
  exact h

/-- For Galois `L / K` the norm is the product of the conjugates. -/
lemma finAdeleIncl_adeleNorm [IsGalois K L] :
    ∀ y : 𝔸f L, finAdeleIncl K L (adeleNorm K L y) = ∏ σ : Gal(L/K), adeleMap σ y := by
  have h_norm : Continuous fun z : 𝔸f L ↦ finAdeleIncl K L (adeleNorm K L z) :=
    (continuous_adeleMap _).comp (continuous_adeleNorm K L)
  have h_prod : Continuous fun z : 𝔸f L ↦ ∏ σ : Gal(L/K), adeleMap (σ : L →+* L) z :=
    continuous_finsetProd _ fun σ _ ↦ continuous_adeleMap _
  refine fun y ↦ congrFun (denseRange_algebraMap_finAdele.equalizer h_norm h_prod
    (funext fun x ↦ ?_)) y
  have h_conj (σ : Gal(L/K)) : adeleMap (σ : L →+* L) (x : 𝔸f L) = ((σ x : L) : 𝔸f L) :=
    adeleMap_algebraMap (σ : L →+* L) x
  simp only [Function.comp_apply, adeleNorm_algebraMap, h_conj]
  rw [← map_prod (algebraMap L (𝔸f L)), ← Algebra.norm_eq_prod_automorphisms]
  exact adeleMap_algebraMap (algebraMap K L) _

variable {L} in
/-- The local norm `L_w^× → K_v^×`: the `v`-coordinate of the norm of the idele supported at `w`. -/
noncomputable def localNorm (w : FinPlace L) : (LocField w)ˣ →* (LocField (FinPlace.below K w))ˣ :=
  ((ideleAt (w.below K)).comp (Units.map (adeleNorm K L))).comp (locIdele w)

variable {K L}

lemma adeleNorm_mem_Ô {y : 𝔸f L} (hy : y ∈ Ô L) : adeleNorm K L y ∈ Ô K := by
  refine denseRange_algebraMap_Ô.induction_on (p := fun z : Ô L ↦ adeleNorm K L z.val ∈ Ô K)
    ⟨y, hy⟩ ?_ fun a ↦ ?_
  · exact isCompact_Ô.isClosed.preimage
      ((continuous_adeleNorm K L).comp continuous_subtype_val)
  · rw [coe_algebraMap_Ô, adeleNorm_algebraMap]
    exact algebraMap_mem_Ô.2 (Algebra.isIntegral_norm K a.isIntegral_coe)

/-- The norm of a one-place idele is a one-place idele: away from `v`, an idempotent of `K` kills
the difference from `1`. -/
lemma adeleNorm_locIdele (w : FinPlace L) (y : (LocField w)ˣ) :
    (locIdele w y).map (adeleNorm K L) = locIdele (FinPlace.below K w) (localNorm K w y) := by
  refine Units.ext (RestrictedProduct.ext _ _ fun v ↦ ?_)
  by_cases hv : v = w.below K
  · subst hv
    rw [locIdele_apply_self]
    rfl
  · rw [locIdele_apply_of_ne hv]
    have h_absorb : finAdeleIncl K L (idem {v}) * (locIdele w y).val =
        finAdeleIncl K L (idem {v}) := by
      refine RestrictedProduct.ext _ _ fun t ↦ ?_
      rw [finAdele_mul_apply]
      by_cases ht : t = w
      · subst ht
        have h0 : finAdeleIncl K L (idem {v}) t = 0 := by
          rw [adeleMap_apply _ (rfl : t.comap (algebraMap K L) = t.below K),
            idem_of_notMem (by simpa using Ne.symm hv), map_zero]
        rw [h0, zero_mul]
      · rw [locIdele_apply_of_ne ht, mul_one]
    have h := congrArg (adeleNorm K L) h_absorb
    rw [map_mul, adeleNorm_finAdeleIncl] at h
    have h_at := congrArg (fun z : 𝔸f K ↦ z v) h
    simpa [finAdele_mul_apply, finAdele_pow_apply, idem_of_mem (Set.mem_singleton v)] using h_at

/-- Norms of units are units: both `N y` and `N y⁻¹` are integral. -/
lemma v_adeleNorm_eq_one {y : (𝔸f L)ˣ} (hy : y ∈ idelesUnitOff ∅)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Valued.v (adeleNorm K L y.val v) = 1 := by
  have h_int (z : (𝔸f L)ˣ) (hz : z ∈ idelesUnitOff (K := L) ∅) :
      Valued.v (adeleNorm K L z.val v) ≤ 1 :=
    mem_Ô.1 (adeleNorm_mem_Ô (mem_Ô.2 fun w ↦
      (mem_idelesUnitOff.1 hz w (Set.notMem_empty w)).le)) v
  have h_one : adeleNorm K L y.val * adeleNorm K L (y⁻¹).val = 1 := by
    rw [← map_mul, y.mul_inv, map_one]
  have h_mul : Valued.v (adeleNorm K L y.val v) * Valued.v (adeleNorm K L (y⁻¹).val v) = 1 := by
    have h : adeleNorm K L y.val v * adeleNorm K L (y⁻¹).val v = 1 :=
      congrArg (fun z : 𝔸f K ↦ z v) h_one
    rw [← map_mul, h, map_one]
  refine le_antisymm (h_int y hy) (not_lt.1 fun h ↦ ?_)
  have h_small := (mul_le_of_le_one_right zero_le' (h_int _ (inv_mem hy))).trans_lt h
  rw [h_mul] at h_small
  exact lt_irrefl _ h_small

variable [IsCMField K] [IsCMField L]

@[simp]
lemma adeleNorm_star (z : 𝔸f L) : adeleNorm K L (star z) = star (adeleNorm K L z) := by
  have h := Algebra.norm_eq_of_equiv_equiv (starRingAut : 𝔸f K ≃+* 𝔸f K)
    (starRingAut : 𝔸f L ≃+* 𝔸f L) (RingHom.ext (adeleMap_star (algebraMap K L))) z
  have h' := congrArg (starRingAut : 𝔸f K ≃+* 𝔸f K) h
  rw [RingEquiv.apply_symm_apply] at h'
  exact h'.symm

lemma units_map_adeleNorm_star (w : (𝔸f L)ˣ) :
    Units.map (adeleNorm K L) (star w) = star (w.map (adeleNorm K L)) :=
  Units.ext (adeleNorm_star w.val)

end New

end AdeleNorm

/-! ## The norm keeps the module -/

section NormAbsValue

open NumberField Valued Module MeasureTheory Measure WithZero Matrix

namespace New

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {w : FinPlace L}

/-- Multiplication by `y` on `𝔸f L ≅ (𝔸f K)ⁿ` is a matrix over `K` of determinant `N y`, so the
two modules are the same volume factor. -/
lemma finIdeleAbs_adeleNorm (y : (𝔸f L)ˣ) :
    finIdeleAbs (Units.map (adeleNorm K L) y) = finIdeleAbs y := by
  let b : Basis (Fin (finrank K L)) K L := finBasis K L
  let β := adeleBasis b
  let M : GL (Fin (finrank K L)) (𝔸f K) := Units.map (Algebra.leftMulMatrix β).toMonoidHom y
  have h_det : M.det = Units.map (adeleNorm K L) y :=
    Units.ext (Algebra.norm_eq_matrix_det β y.val).symm
  have h_cont_symm : Continuous β.equivFun.symm := by
    have h : ⇑β.equivFun.symm = adeleCombination b := funext (adeleBasis_equivFun_symm K L b)
    rw [h]
    exact continuous_adeleCombination b
  let e : 𝔸f L ≃ₜ+ (Fin (finrank K L) → 𝔸f K) :=
    { β.equivFun.toAddEquiv with
      continuous_toFun := continuous_adeleBasis_equivFun K L b
      continuous_invFun := h_cont_symm }
  have h_semiconj (x : 𝔸f L) : e (y.val * x) = M.val *ᵥ e x :=
    (LinearMap.toMatrix_mulVec_repr β β (Algebra.lmul (𝔸f K) (𝔸f L) y.val) x).symm
  have h_over_K : volume.map (fun x : 𝔸f L ↦ y.val * x) =
      ENNReal.ofReal (finIdeleAbs (Units.map (adeleNorm K L) y))⁻¹ • volume := by
    rw [← h_det]
    exact map_addHaar_eq_smul_of_semiconj _ e h_semiconj (by fun_prop)
      (map_mulVec_haar_finAdele volume M)
  have h_over_L : volume.map (fun x : 𝔸f L ↦ y.val * x) =
      ENNReal.ofReal (finIdeleAbs y)⁻¹ • volume := by
    have h : (distribHaarChar (𝔸f L) y : ℝ)⁻¹ = (finIdeleAbs y)⁻¹ :=
      (genIndex_eq_inv_distribHaarChar y).symm.trans (genIndex_eq_inv_finIdeleAbs y)
    rw [← h]
    exact map_smul_eq_inv_distribHaarChar_smul y
  have h := congrArg (fun m : Measure (𝔸f L) ↦ m (Ô L : Set (𝔸f L)))
    (h_over_K.symm.trans h_over_L)
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rw [ENNReal.mul_left_inj (isOpen_Ô.measure_ne_zero volume ⟨0, zero_mem _⟩)
    isCompact_Ô.measure_ne_top] at h
  exact inv_inj.1 ((ENNReal.ofReal_eq_ofReal_iff (inv_nonneg.2 ideleAbs_pos.le)
    (inv_nonneg.2 ideleAbs_pos.le)).1 h)

@[simp]
lemma norm_localNorm (y : (LocField w)ˣ) : ‖(localNorm K w y).val‖ = ‖y.val‖ := by
  have h := finIdeleAbs_adeleNorm (K := K) (locIdele w y)
  rwa [adeleNorm_locIdele, finIdeleAbs_locIdele, finIdeleAbs_locIdele] at h

/-- With `q_v ^ f = q_w`, the local norm multiplies valuations by `f`. -/
lemma v_localNorm {f : ℕ} (hf : (w.below K).q ^ f = w.q) (y : (LocField w)ˣ) :
    v (localNorm K w y).val = v y.val ^ f := by
  have h := norm_localNorm (K := K) y
  rw [norm_locField_eq_q_zpow (localNorm K w y).ne_zero, norm_locField_eq_q_zpow y.ne_zero,
    ← hf, Nat.cast_pow, ← zpow_natCast, ← zpow_mul] at h
  have hq : (1 : ℝ) < (w.below K).q := by exact_mod_cast (w.below K).one_lt_q
  have h_log := (zpow_right_strictMono₀ hq).injective h
  rw [← exp_log ((Valuation.ne_zero_iff _).2 (localNorm K w y).ne_zero),
    ← exp_log ((Valuation.ne_zero_iff _).2 y.ne_zero), ← WithZero.exp_nsmul, h_log, nsmul_eq_mul]

end New

end NormAbsValue
