import Lib.Adelic.Unitary.Defs
import Lib.General.Analysis.FourierTransforms
import Lib.General.NumberTheory.EmbeddingsAndDifferent

/-!
# Standard character, self-duality, strong approximation and one-sided Poisson summation

Model. A finite adele is rational plus integral, so questions about `ψf` become statements about
traces and the dual lattice; the infinite part is pinned down by a dual basis. Strong
approximation is elementary: the box `C` meets every class of `𝔸/E`, a pigeonhole in `C` gives
`λ ∈ E` which is small everywhere except at one finite place `w`, and `𝔸 = E + λ C`. Rational points
of unitary groups are discrete because their entries lie in a discrete lattice. One-sided Poisson
summation is a Fourier series on `𝔸/E` with controlled coefficients, compared with the sum over a
tiling of the adeles by a fundamental domain.
-/

namespace New

open NumberField Matrix Function Subtype

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} (V : Space E n s)

instance {E : Type*} [Field E] [NumberField E] : Nontrivial (𝔸f E) := by
  obtain ⟨w⟩ : Nonempty (FinPlace E) := (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum
    (RingOfIntegers.not_isField E)).nonempty
  refine ⟨0, 1, fun h ↦ ?_⟩
  have h_w := congrArg (evalAt w) h
  rw [map_zero, map_one] at h_w
  exact zero_ne_one h_w

namespace Space

lemma adeleMatrix_ratEmbed (γ : U V.J) :
    (V.ratEmbed γ).adeleMatrix = V.x⁻¹ * ((γ : GL n E) : Matrix n n E).map toAdele * V.x := rfl

/-- The finite part of the frame `x`. -/
@[local simp]
noncomputable def xFin : GL n (𝔸f E) := V.x.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))

lemma coe_embFin (γ : U V.J) : (V.embFin γ : GL n (𝔸f E)) =
    V.xFin⁻¹ * GeneralLinearGroup.map (algebraMap E (𝔸f E)) (γ : GL n E) * V.xFin := by
  refine Units.ext ?_
  change (V.x⁻¹.val * ((γ : GL n E) : Matrix n n E).map toAdele * V.x.val).map
      (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) =
    V.xFin⁻¹.val * ((γ : GL n E) : Matrix n n E).map (algebraMap E (𝔸f E)) * V.xFin.val
  rw [Matrix.map_mul, Matrix.map_mul]
  rfl

@[simp]
lemma _root_.New.stdSpace_embFin (γ : U (stdSpace E n).J) :
    ((stdSpace E n).embFin γ).val = GeneralLinearGroup.map (algebraMap E (𝔸f E)) γ := by
  have h : (stdSpace E n).xFin = 1 :=
    map_one (GeneralLinearGroup.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))
  rw [coe_embFin, h, inv_one, one_mul, mul_one]

instance fact_embFin_injective : Fact (Injective V.embFin) := by
  refine ⟨fun a b h ↦ ?_⟩
  have h' := congrArg (fun g : Gf E n ↦ (g.val : GL n (𝔸f E))) h
  simp only [coe_embFin, mul_left_inj, mul_right_inj] at h'
  exact Subtype.ext <| Units.ext <|
    Matrix.map_injective (algebraMap E (𝔸f E)).injective (congrArg Units.val h')

lemma ratEmbed_injective : Injective V.ratEmbed := fun _ _ h ↦
  V.fact_embFin_injective.out (congrArg Prod.snd h)

/-- `Γ` is discrete: the entries of `x γ x⁻¹ - 1` lie in the discrete lattice of rational
matrices. -/
instance discreteTopology_Gamma : DiscreteTopology V.Γ := by
  have h_zero : IsOpen ({0} : Set (ratMatrices E n n)) := isOpen_discrete _
  obtain ⟨W, hW, h_eq⟩ := isOpen_induced_iff.1 h_zero
  let f (g : V.Γ) : Matrix n n (𝔸 E) := (V.toRatCoords g.val : GL n (𝔸 E)).val - 1
  have h_mem (g : V.Γ) : f g ∈ ratMatrices E n n := by
    obtain ⟨γ, hγ⟩ : ∃ γ : U V.J, V.ratEmbed γ = g := g.prop
    refine sub_mem ⟨(γ : GL n E).val, ?_⟩
      ⟨1, Matrix.map_one (toAdele : E →+* 𝔸 E) (map_zero _) (map_one _)⟩
    rw [← hγ]
    change _ = (V.toRatCoords (V.toRatCoords.symm
      (U.map toAdele (fun y ↦ (star_toAdele y).symm) rfl γ)) : GL n (𝔸 E)).val
    rw [MulEquiv.apply_symm_apply]
    rfl
  have h_cont : Continuous f := by
    have h : Continuous fun g : V.Γ ↦ V.x.val * g.val.adeleMatrix * V.x⁻¹.val :=
      (continuous_const.matrix_mul (G.continuous_adeleMatrix.comp continuous_subtype_val)
        ).matrix_mul continuous_const
    exact h.sub continuous_const
  have h_one : ({1} : Set V.Γ) = f ⁻¹' W := by
    ext g
    have h : f g ∈ W ↔ (⟨f g, h_mem g⟩ : ratMatrices E n n) = 0 :=
      Set.ext_iff.1 h_eq ⟨f g, h_mem g⟩
    rw [Set.mem_singleton_iff, Set.mem_preimage, h]
    refine Iff.trans ?_ Subtype.ext_iff.symm
    change g = 1 ↔ (V.toRatCoords g.val : GL n (𝔸 E)).val - 1 = 0
    rw [sub_eq_zero, Units.val_eq_one, OneMemClass.coe_eq_one, EmbeddingLike.map_eq_one_iff,
      OneMemClass.coe_eq_one]
  refine discreteTopology_of_isOpen_singleton_one ?_
  rw [h_one]
  exact hW.preimage h_cont

instance {S : Subgroup (U V.J)} : DiscreteTopology (Subgroup.map V.ratEmbed S) :=
  .of_subset V.discreteTopology_Gamma (S.map_le_range V.ratEmbed)

end Space

end New

/-!
## The standard additive character: conductor, nondegeneracy, E self-dual
-/

namespace New

open NumberField RingOfIntegers AddChar FractionalIdeal Finset Variety Algebra Int InfinitePlace

variable {E : Type*} [Field E] [NumberField E]

/-! ### The finite character -/

lemma isOfFinOrder_ψf (x : 𝔸f E) : IsOfFinOrder (ψf E x : ℂ) := by
  -- `ψf x = 𝐞 q` with `q` rational
  set q : ℚ := Algebra.trace ℚ E (ratPart E x) with hq
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨q.den, q.den_pos, ?_⟩
  have h : ψf E x = Real.fourierChar (q : ℝ) := rfl
  rw [← Circle.coe_pow, Circle.coe_eq_one, h, ← AddChar.map_nsmul_eq_pow, fourierChar_eq_one_iff]
  exact ⟨q.num, by rw [nsmul_eq_mul]; exact_mod_cast Rat.den_mul_eq_num q⟩

@[fun_prop]
lemma continuous_ψf : Continuous (ψf E) := by
  -- locally constant: unchanged by integral translations
  refine IsLocallyConstant.continuous <| (IsLocallyConstant.iff_exists_open _).2 fun x ↦
    ⟨(fun y ↦ y - x) ⁻¹' (Ô E : Set (𝔸f E)), isOpen_Ô.preimage (by fun_prop), by simp,
      fun y hy ↦ ?_⟩
  rw [← sub_add_cancel y x, AddChar.map_add_eq_mul, ψf_eq_one_of_mem hy, one_mul]

lemma stdAddChar_eq_mul_ψf (x : 𝔸 E) :
    stdAddChar E x = Real.fourierChar (-∑ w : InfinitePlace E, 2 * (x.1 w).re) * ψf E x.2 := rfl

@[fun_prop]
lemma continuous_stdAddChar : Continuous (stdAddChar E) := by
  simp only [funext stdAddChar_eq_mul_ψf]
  fun_prop

lemma exists_ψf_eq_fourierChar (x : 𝔸f E) : ∃ q : ℚ, ψf E x = Real.fourierChar q :=
  ⟨Algebra.trace ℚ E (ratPart E x), rfl⟩

/-- The annihilator of `Ô` is given by the inverse different (a dual lattice). -/
lemma forall_ψf_mul_eq_one_iff {x : 𝔸f E} :
    (∀ u ∈ Ô E, ψf E (u * x) = 1) ↔
      ∀ d ∈ differentIdeal ℤ (𝓞 E), algebraMap E (𝔸f E) d * x ∈ Ô E := by
  obtain ⟨a, ha⟩ : ∃ a : E, x - algebraMap E (𝔸f E) a ∈ Ô E := exists_sub_mem_Ô x
  have h_int (b : 𝓞 E) : algebraMap E (𝔸f E) b ∈ Ô E := coe_mem_Ô b
  have h_ψ (b : 𝓞 E) :
      ψf E (algebraMap E (𝔸f E) b * x) = Real.fourierChar (Algebra.trace ℚ E (b * a)) :=
    ψf_eq_of_sub_mem E (by rw [map_mul, ← mul_sub]; exact mul_mem (h_int b) ha)
  have h_mem (d : 𝓞 E) : algebraMap E (𝔸f E) d * x ∈ Ô E ↔ IsIntegral ℤ (d * a) := by
    rw [← sub_add_cancel x (algebraMap E (𝔸f E) a), mul_add,
      add_mem_cancel_left (mul_mem (h_int d) ha), ← map_mul]
    exact algebraMap_mem_Ô
  -- it is enough to test on algebraic integers: `u = b - N o` with `N a` integral
  have h_test : (∀ u ∈ Ô E, ψf E (u * x) = 1) ↔
      ∀ b : 𝓞 E, ψf E (algebraMap E (𝔸f E) b * x) = 1 := by
    refine ⟨fun h b ↦ h _ (h_int b), fun h u hu ↦ ?_⟩
    obtain ⟨N, hN, h_N⟩ : ∃ N : ℕ, N ≠ 0 ∧ (N : 𝔸f E) * algebraMap E (𝔸f E) a ∈ Ô E := by
      simpa using exists_forall_mul_mem_Ô ![algebraMap E (𝔸f E) a]
    obtain ⟨b, o, ho⟩ := exists_dvd_algebraMap_sub (a := (N : 𝓞 E)) (by exact_mod_cast hN) ⟨u, hu⟩
    rw [map_natCast] at ho
    have h_val := congrArg (Ô E).subtype ho
    rw [map_sub, map_mul, map_natCast] at h_val
    change algebraMap E (𝔸f E) b - u = (N : 𝔸f E) * (o : 𝔸f E) at h_val
    have h_u : u = algebraMap E (𝔸f E) b - (N : 𝔸f E) * (o : 𝔸f E) := by
      rw [← h_val, sub_sub_cancel]
    have h_err : u * x - algebraMap E (𝔸f E) b * x ∈ Ô E := by
      have h_eq : u * x - algebraMap E (𝔸f E) b * x =
          -((o : 𝔸f E) * ((N : 𝔸f E) * algebraMap E (𝔸f E) a) +
            (N : 𝔸f E) * (o : 𝔸f E) * (x - algebraMap E (𝔸f E) a)) := by
        rw [h_u]
        ring
      rw [h_eq]
      exact neg_mem (add_mem (mul_mem o.2 h_N) (mul_mem (mul_mem (natCast_mem _ _) o.2) ha))
    rw [← add_sub_cancel (algebraMap E (𝔸f E) b * x) (u * x), AddChar.map_add_eq_mul, h,
      ψf_eq_one_of_mem h_err, mul_one]
  calc (∀ u ∈ Ô E, ψf E (u * x) = 1)
    _ ↔ ∀ b : 𝓞 E, ∃ k : ℤ, Algebra.trace ℚ E (b * a) = k := by
      rw [h_test]
      simp only [h_ψ, fourierChar_eq_one_iff, ← Rat.cast_intCast (α := ℝ), Rat.cast_inj]
    _ ↔ a ∈ dual ℤ ℚ (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) := by
      simp [mem_dual, mul_comm a, eq_comm]
    _ ↔ a ∈ (differentIdeal ℤ (𝓞 E) : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)⁻¹ := by
      rw [coeIdeal_differentIdeal ℤ ℚ E, inv_inv]
    _ ↔ ∀ d ∈ differentIdeal ℤ (𝓞 E), algebraMap E (𝔸f E) d * x ∈ Ô E := by
      simp [h_mem, mem_inv_iff, differentIdeal_ne_bot, mul_comm a,
        IsIntegralClosure.isIntegral_iff (A := 𝓞 E)]

/-- A finite adele all of whose multiples are integral is zero: otherwise multiply one component
into `ϖ⁻¹`. -/
lemma eq_zero_of_forall_mul_integral {a : 𝔸f E} (h_int : ∀ x : 𝔸f E, x * a ∈ Ô E) : a = 0 := by
  refine RestrictedProduct.ext _ _ fun w ↦ ?_
  change a w = 0
  by_contra h
  have h_w := mem_Ô.1 (h_int (singleAdele w ((uniformizer w)⁻¹.val * (a w)⁻¹))) w
  rw [finAdele_mul_apply, singleAdele_same, inv_mul_cancel_right₀ h, Units.val_inv_eq_inv_val,
    map_inv₀, v_uniformizer, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at h_w
  omega

lemma eq_of_forall_ψf_mul_eq {a b : 𝔸f E} (hab : ∀ t : 𝔸f E, ψf E (t * a) = ψf E (t * b)) :
    a = b := by
  refine sub_eq_zero.1 (eq_zero_of_forall_mul_integral fun t ↦ ?_)
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot : differentIdeal ℤ (𝓞 E) ≠ ⊥)
  have h_unit : IsUnit (algebraMap E (𝔸f E) d) :=
    (IsUnit.mk0 (d : E) (by simpa using hd0)).map _
  obtain ⟨r, hr⟩ := h_unit.dvd (a := t)
  have h_triv : ∀ u ∈ Ô E, ψf E (u * (r * (a - b))) = 1 := fun u _ ↦ by
    rw [← mul_assoc, mul_sub, AddChar.map_sub_eq_div, hab, div_self']
  have h := forall_ψf_mul_eq_one_iff.1 h_triv d hd
  rwa [hr, mul_assoc]

lemma ψf_star [IsCMField E] (x : 𝔸f E) : ψf E (star x) = ψf E x := by
  have h : star x - algebraMap E (𝔸f E) (star (ratPart E x)) ∈ Ô E := by
    rw [← star_algebraMap_finAdele, ← star_sub]
    exact star_mem_Ô (sub_ratPart_mem E x)
  rw [ψf_eq_of_sub_mem E h]
  exact congrArg (fun t : ℚ ↦ Real.fourierChar (t : ℝ))
    (trace_eq_of_algEquiv starRingAut.toRatAlgEquiv (ratPart E x))

variable [IsTotallyComplex E] [PlaceEmbedding E]

/-! ### Norm and trace through the chosen embeddings -/

lemma abs_norm_eq_prod_norm_sq (x : E) :
    |(Algebra.norm ℚ x : ℝ)| = ∏ v : InfinitePlace E, ‖Φ v x‖ ^ 2 := by
  have h_abs (v : InfinitePlace E) : v x = ‖Φ v x‖ := by
    conv_lhs => rw [← mk_Φ v]
    rfl
  rw [← Rat.cast_abs, ← prod_eq_abs_norm x]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have h_two : mult v = 2 :=
    if_neg (not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex v))
  rw [h_two, h_abs]

lemma one_le_prod_norm_Φ {y : E} (hy_int : IsIntegral ℤ y) (hy : y ≠ 0) :
    1 ≤ ∏ v : InfinitePlace E, ‖Φ v y‖ := by
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hy_int)
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (Algebra.norm_ne_zero_iff.2 hy) (by rw [← hk, map_zero])
  have h_norm : (1 : ℝ) ≤ |(Algebra.norm ℚ y : ℝ)| := by
    rw [← hk]
    simp only [eq_intCast, Rat.cast_intCast]
    exact_mod_cast one_le_abs hk0
  rwa [abs_norm_eq_prod_norm_sq, prod_pow, one_le_sq_iff₀ (by positivity)] at h_norm

lemma trace_eq_sum_Φ (x : E) : Algebra.trace ℚ E x = ∑ w : InfinitePlace E, 2 * (Φ w x).re := by
  have h : ((Algebra.trace ℚ E x : ℚ) : ℂ) = ∑ σ : E →+* ℂ, σ x := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom E ℂ) (fun σ ↦ σ x) (fun τ ↦ τ x) fun _ ↦ rfl,
      ← trace_eq_sum_embeddings ℂ, eq_ratCast]
  rw [sum_embeddings_eq_sum_pairs] at h
  simpa [Complex.re_sum, two_mul] using congrArg Complex.re h

/-! ### The annihilator of the rational points -/

@[simp]
lemma stdAddChar_toAdele (x : E) : stdAddChar E (toAdele x) = 1 := by
  rw [stdAddChar_eq_mul_ψf]
  simp only [toAdele_apply_fst, toAdele_apply_snd]
  rw [← trace_eq_sum_Φ, ψf_coe, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- Dual basis: a point of `ℂ^places` with rational traces against `E` comes from `E`. -/
lemma exists_eq_Φ_of_forall_sum_re_rat {z : InfinitePlace E → ℂ}
    (h_trace : ∀ b : E, ∃ q : ℚ, ∑ w : InfinitePlace E, 2 * (Φ w b * z w).re = q) :
    ∃ a : E, z = fun w : InfinitePlace E ↦ Φ w a := by
  classical
  let v := integralBasis E
  choose q hq using fun i ↦ h_trace (v i)
  -- the element with the same traces against the basis
  let a : E := ∑ i, q i • v.traceDual i
  have h_a (j) : Algebra.trace ℚ E (v j * a) = q j := by
    simp [a, mul_sum, map_sum]
  obtain ⟨e, -, he⟩ := exists_mixedEquiv (E := E)
  let β := (mixedEmbedding.latticeBasis E).map e
  have hβ (i) : β i = fun w : InfinitePlace E ↦ Φ w (v i) := by simp [β, v, he]
  let y : InfinitePlace E → ℂ := fun w ↦ z w - Φ w a
  -- the difference pairs to zero with the basis, hence with everything
  let ℓ : (InfinitePlace E → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∑ w, 2 * (u w * y w).re
      map_add' := fun u u' ↦ by
        simp only [Pi.add_apply, add_mul, Complex.add_re, mul_add, sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [Pi.smul_apply, Complex.real_smul, mul_assoc, Complex.re_ofReal_mul,
          RingHom.id_apply, smul_eq_mul, mul_sum, mul_left_comm (2 : ℝ)] }
  have hℓ : ℓ = 0 := by
    refine β.ext fun i ↦ ?_
    have h1 : ∑ w : InfinitePlace E, 2 * (Φ w (v i) * Φ w a).re = q i := by
      rw [← h_a i, trace_eq_sum_Φ]
      simp only [map_mul]
    change ∑ w, 2 * (β i w * y w).re = 0
    simp only [hβ, y, mul_sub, Complex.sub_re, sum_sub_distrib]
    rw [hq i, h1, sub_self]
  have h_sq : ∑ w, 2 * Complex.normSq (y w) = 0 := by
    have h := LinearMap.congr_fun hℓ fun w ↦ (starRingEnd ℂ) (y w)
    change ∑ w, 2 * ((starRingEnd ℂ) (y w) * y w).re = 0 at h
    simpa only [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] using h
  refine ⟨a, funext fun w ↦ sub_eq_zero.1 ?_⟩
  have h_w := (sum_eq_zero_iff_of_nonneg fun u _ ↦
    mul_nonneg zero_le_two (Complex.normSq_nonneg (y u))).1 h_sq w (mem_univ w)
  exact Complex.normSq_eq_zero.1 (by linarith)

lemma mem_ratAdeles_of_stdAddChar_eq_one {x : 𝔸 E}
    (hx : ∀ a : E, stdAddChar E (toAdele a * x) = 1) :
    x ∈ ratAdeles E := by
  let T (b : E) : ℝ := ∑ w : InfinitePlace E, 2 * (Φ w b * x.1 w).re
  have h_prod (b : E) : Real.fourierChar (-T b) * ψf E (algebraMap E (𝔸f E) b * x.2) = 1 := by
    simpa [T, stdAddChar_eq_mul_ψf] using hx b
  have h_rat (b : E) : ∃ q : ℚ, T b = q := by
    obtain ⟨q, hq⟩ := exists_ψf_eq_fourierChar (algebraMap E (𝔸f E) b * x.2)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, -T b + q = k :=
      fourierChar_eq_one_iff.1 (by rw [AddChar.map_add_eq_mul, ← hq, h_prod])
    exact ⟨q - k, by push_cast; linarith⟩
  obtain ⟨a, h_inf⟩ : ∃ a : E, x.1 = fun w ↦ Φ w a := exists_eq_Φ_of_forall_sum_re_rat h_rat
  -- the finite part agrees with `a` on rational multipliers, hence on all of them
  have h_fin : x.2 - algebraMap E (𝔸f E) a = 0 := by
    have h_rat_triv (b : E) :
        ψf E (algebraMap E (𝔸f E) b * (x.2 - algebraMap E (𝔸f E) a)) = 1 := by
      have h_T : T b = Algebra.trace ℚ E (b * a) := by
        simp only [T, h_inf, trace_eq_sum_Φ, map_mul]
      have h_eq : ψf E (algebraMap E (𝔸f E) b * x.2) = Real.fourierChar (T b) := by
        have h1 := h_prod b
        rw [AddChar.map_neg_eq_inv, inv_mul_eq_one] at h1
        exact h1.symm
      rw [mul_sub, AddChar.map_sub_eq_div, h_eq, ← map_mul, ψf_coe, h_T, div_self']
    refine eq_of_forall_ψf_mul_eq fun t ↦ ?_
    obtain ⟨N, hN, h_N⟩ : ∃ N : ℕ, N ≠ 0 ∧
        (N : 𝔸f E) * (x.2 - algebraMap E (𝔸f E) a) ∈ Ô E := by
      simpa using exists_forall_mul_mem_Ô ![x.2 - algebraMap E (𝔸f E) a]
    obtain ⟨c, hc⟩ := (isUnit_natCast_finAdele (E := E) hN).dvd (a := t)
    obtain ⟨b, hb⟩ := exists_sub_mem_Ô c
    have h_split : t * (x.2 - algebraMap E (𝔸f E) a) =
        algebraMap E (𝔸f E) (N * b) * (x.2 - algebraMap E (𝔸f E) a) +
          (c - algebraMap E (𝔸f E) b) * ((N : 𝔸f E) * (x.2 - algebraMap E (𝔸f E) a)) := by
      rw [hc, map_mul, map_natCast]
      ring
    rw [mul_zero, AddChar.map_zero_eq_one, h_split, AddChar.map_add_eq_mul, h_rat_triv,
      ψf_eq_one_of_mem (mul_mem hb h_N), mul_one]
  exact ⟨a, Prod.ext h_inf.symm (sub_eq_zero.1 h_fin).symm⟩

lemma eq_zero_of_forall_stdAddChar_eq_one {x : 𝔸 E} (hx : ∀ u : 𝔸 E, stdAddChar E (u * x) = 1) :
    x = 0 := by
  obtain ⟨a, rfl⟩ : ∃ a : E, toAdele a = x := mem_ratAdeles_of_stdAddChar_eq_one fun b ↦
    hx (toAdele b)
  have h_fin : algebraMap E (𝔸f E) a = 0 := eq_of_forall_ψf_mul_eq fun t ↦ by
    simpa [stdAddChar_eq_mul_ψf] using hx (0, t)
  rw [(map_eq_zero (algebraMap E (𝔸f E))).1 h_fin, map_zero]

end New

/-! ## A totally complex field is its own annihilator in its adeles, also for matrices -/

section AdeleSelfDual

open NumberField Matrix Circle

namespace New

variable {E m n : Type*} [Field E] [NumberField E]

lemma ψf_inv_two_mul_add_star [IsCMField E] (x : 𝔸f E) :
    ψf E ((2⁻¹ : E) * (x + star x)) = ψf E x := by
  set c : 𝔸f E := algebraMap E (𝔸f E) 2⁻¹ with hc
  change ψf E (c * (x + star x)) = ψf E x
  have h_c : star c = c := by
    rw [hc, star_algebraMap_finAdele, star_inv₀, star_ofNat]
  have h_star : ψf E (c * star x) = ψf E (c * x) := by
    rw [← ψf_star (c * x), star_mul', h_c]
  have h_half : c + c = 1 := by
    rw [hc, ← map_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  rw [mul_add, AddChar.map_add_eq_mul, h_star, ← AddChar.map_add_eq_mul, ← add_mul, h_half,
    one_mul]

lemma stdAddChar_inv_two_mul_add_star {E : Type*} [Field E] [CMType E] (x : 𝔸 E) :
    stdAddChar E (toAdele 2⁻¹ * (x + star x)) = stdAddChar E x := by
  simp [stdAddChar_eq_mul_ψf, ψf_inv_two_mul_add_star, ← two_mul, map_ofNat]

variable [IsTotallyComplex E] [PlaceEmbedding E] [Fintype m] [Fintype n]

/-- `E` is its own annihilator: `x ↦ ψ (a x)`, `a ∈ E`, is a dual family for `𝔸 / E`. -/
instance isDualFamily_ratAdeles :
    IsDualFamily (ratAdeles E) (fun (a : E) (x : 𝔸 E) ↦ stdAddChar E (toAdele a * x)) where
  periodic a := by
    refine ⟨continuous_subtype_val.comp (continuous_stdAddChar.comp (by fun_prop)), ?_⟩
    rintro _ ⟨b, rfl⟩ x
    change (stdAddChar E (toAdele a * (toAdele b + x)) : ℂ) = stdAddChar E (toAdele a * x)
    rw [mul_add, AddChar.map_add_eq_mul, ← map_mul toAdele, stdAddChar_toAdele, one_mul]
  add_left a b x := by
    rw [map_add, add_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
  add_right a x y := by
    rw [mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  norm_eq_one _ _ := norm_coe _
  mem_of_forall_eq_one x hx := mem_ratAdeles_of_stdAddChar_eq_one fun a ↦ coe_eq_one.1 (hx a)
  eq_zero_of_forall_eq_one a ha := by
    refine (map_eq_zero (toAdele : E →+* 𝔸 E)).1
      (eq_zero_of_forall_stdAddChar_eq_one fun u ↦ ?_)
    rw [mul_comm]
    exact coe_eq_one.1 (ha u)

open scoped Classical in
/-- The same for matrices with the trace pairing. -/
instance isDualFamily_ratMatrices :
    IsDualFamily (ratMatrices E m n) (fun (a : Matrix n m E) (x : Matrix m n (𝔸 E)) ↦
      stdAddChar E (trace (a.map toAdele * x))) where
  periodic a := by
    refine ⟨(continuous_stdAddChar.comp (by fun_prop)).subtype_val, ?_⟩
    rintro _ ⟨γ, rfl⟩ x
    have h_rat : trace (a.map toAdele * γ.map (toAdele : E →+* 𝔸 E)) =
        toAdele (trace (a * γ)) := by
      rw [← Matrix.map_mul]
      exact (AddMonoidHom.map_trace (toAdele : E →+* 𝔸 E).toAddMonoidHom (a * γ)).symm
    change (stdAddChar E (trace (a.map toAdele * (γ.map toAdele + x))) : ℂ) =
      stdAddChar E (trace (a.map toAdele * x))
    rw [Matrix.mul_add, trace_add, AddChar.map_add_eq_mul, h_rat, stdAddChar_toAdele, one_mul]
  add_left a b x := by
    rw [Matrix.map_add _ (map_add toAdele), Matrix.add_mul, trace_add, AddChar.map_add_eq_mul,
      Circle.coe_mul]
  add_right a x y := by
    rw [Matrix.mul_add, trace_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  norm_eq_one _ _ := norm_coe _
  mem_of_forall_eq_one x hx := mem_ratMatrices.2 fun i j ↦
    mem_ratAdeles_of_stdAddChar_eq_one fun a ↦ by
      have h : trace ((Matrix.single j i a).map toAdele * x) = toAdele a * x i j := by
        simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, apply_ite toAdele,
          ite_mul]
      rw [← h]
      exact coe_eq_one.1 (hx (.single j i a))
  eq_zero_of_forall_eq_one a ha := Matrix.ext fun i j ↦
    isDualFamily_ratAdeles.eq_zero_of_forall_eq_one (a i j) fun x ↦ by
      have h : trace (a.map toAdele * Matrix.single j i x) = toAdele (a i j) * x := by
        simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]
      rw [← h]
      exact ha (.single j i x)

end New

end AdeleSelfDual

/-!
## Strong approximation for adeles and density of E at infinity
-/

namespace New

open Set QuotientAddGroup Rat MeasureTheory IsDualFamily Metric Filter WithZero Valued
open scoped Topology

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsTotallyComplex E] [PlaceEmbedding E]

instance : Infinite (FinPlace E) :=
  .of_surjective _
    (HeightOneSpectrum.primesEquiv.surjective.comp (FinPlace.comap_surjective (castHom E)))

/-- The idempotent adele of the finite places in `S`. -/
noncomputable abbrev Exchange.idemAdele (S : Set (FinPlace E)) :
    (NumberField.InfinitePlace E → ℂ) × 𝔸f E := ((0, idem S) : 𝔸 E)

lemma eq_zero_of_forall_stdAddChar_mul_idemAdele {S : Set (FinPlace E)} (hS : S.Nonempty) {r : E}
    (hr : ∀ u : 𝔸 E, stdAddChar E (toAdele r * (Exchange.idemAdele S * u)) = 1) : r = 0 := by
  have h_zero : (toAdele r * Exchange.idemAdele S : 𝔸 E) = 0 :=
    eq_zero_of_forall_stdAddChar_eq_one fun u ↦ by rw [mul_comm u, mul_assoc, hr u]
  obtain ⟨w, hw⟩ := hS
  have h_w := congrArg (fun y : 𝔸 E ↦ y.2 w) h_zero
  have h : algebraMap E (LocField w) r = 0 := by
    change algebraMap E (𝔸f E) r w * idem S w = 0 at h_w
    rwa [idem_of_mem hw, mul_one] at h_w
  exact (map_eq_zero _).1 h

/-- Pigeonhole in the box: a nonzero `l ∈ E` which is small except at the place `w`. -/
lemma exists_toAdele_eq_add_single (w : FinPlace E) {W : Set (𝔸 E)} (hW : W ∈ 𝓝 0) :
    ∃ (l : E) (m : 𝔸 E) (s : LocField w), l ≠ 0 ∧ m ∈ W ∧
      toAdele l = m + (0, singleAdele w s) := by
  obtain ⟨R, -, hC, D, hDC, -, -, h_uniq⟩ := exists_hasFundDomain_toAdele (E := E)
  -- test points with a larger and larger pole at `w`
  let t (j : ℕ) : LocField w := (uniformizer w).val⁻¹ ^ (j + 1)
  have h_t (j : ℕ) : v (t j) = exp ((j : ℤ) + 1) := by
    simp only [t, map_pow, map_inv₀, v_uniformizer, ← exp_neg, neg_neg, ← exp_nsmul]
    congr 1
    simp
  choose a ha using fun j ↦ (h_uniq (0, singleAdele w (t j))).exists
  let c (j : ℕ) : 𝔸 E := toAdele (a j) + (0, singleAdele w (t j))
  have hc (j : ℕ) : c j ∈ closedBall (0 : NumberField.InfinitePlace E → ℂ) R ×ˢ (Ô E : Set (𝔸f E)) :=
    hDC (ha j)
  obtain ⟨c₀, -, φ, hφ, h_lim⟩ := hC.tendsto_subseq hc
  have h_diff : Tendsto (fun k ↦ c (φ (k + 1)) - c (φ k)) atTop (𝓝 0) := by
    simpa using (h_lim.comp (tendsto_add_atTop_nat 1)).sub h_lim
  obtain ⟨k, hk⟩ := (h_diff.eventually_mem hW).exists
  have h_eq : toAdele (a (φ (k + 1)) - a (φ k)) =
      (c (φ (k + 1)) - c (φ k)) + (0, singleAdele w (t (φ k) - t (φ (k + 1)))) := by
    have h_single : ((0, singleAdele w (t (φ k) - t (φ (k + 1)))) : 𝔸 E) =
        (0, singleAdele w (t (φ k))) - (0, singleAdele w (t (φ (k + 1)))) := by
      rw [map_sub, Prod.mk_sub_mk, sub_zero]
    rw [h_single, map_sub]
    simp only [c]
    abel
  refine ⟨_, _, _, fun h0 ↦ ?_, hk, h_eq⟩
  -- at `w` the difference of the test points dominates the integral part
  have h_int : (c (φ (k + 1)) - c (φ k)).2 ∈ Ô E := sub_mem (hc _).2 (hc _).2
  have h_w : (c (φ (k + 1)) - c (φ k)).2 w + (t (φ k) - t (φ (k + 1))) = 0 := by
    have h := congrArg (fun z : 𝔸 E ↦ z.2 w) h_eq
    rw [h0, map_zero] at h
    simp only [Prod.snd_zero, Prod.snd_add, finAdele_zero_apply, finAdele_add_apply,
      singleAdele_same] at h
    exact h.symm
  have h_v : v (t (φ k) - t (φ (k + 1))) = exp ((φ (k + 1) : ℤ) + 1) := by
    rw [Valuation.map_sub_eq_of_lt_right, h_t]
    rw [h_t, h_t, exp_lt_exp]
    have := hφ (Nat.lt_succ_self k)
    simp only [Nat.succ_eq_add_one] at this
    omega
  rw [eq_neg_of_add_eq_zero_right h_w, Valuation.map_neg] at h_v
  have h_le := mem_Ô.1 h_int w
  rw [h_v, ← exp_zero, exp_le_exp] at h_le
  omega

/-- Strong approximation: `E` plus the adeles supported on a nonempty set `S` of finite places is
dense. -/
lemma strong_approximation {S : Set (FinPlace E)} (hS : S.Nonempty) :
    DenseRange fun p : E × 𝔸 E ↦ toAdele p.1 + Exchange.idemAdele S * p.2 := by
  intro x
  rw [mem_closure_iff_nhds]
  intro O hO
  obtain ⟨w, hw⟩ := hS
  obtain ⟨R, -, hC, D, hDC, -, -, h_uniq⟩ := exists_hasFundDomain_toAdele (E := E)
  have h_W : ∀ᶠ m : 𝔸 E in 𝓝 0,
      ∀ c ∈ closedBall (0 : NumberField.InfinitePlace E → ℂ) R ×ˢ (Ô E : Set (𝔸f E)), x + m * c ∈ O := by
    refine hC.eventually_forall_of_forall_eventually fun c _ ↦ ?_
    have h_cont : Continuous fun p : 𝔸 E × 𝔸 E ↦ x + p.1 * p.2 := by fun_prop
    exact h_cont.continuousAt.preimage_mem_nhds (by simpa using hO)
  obtain ⟨l, m, s, hl, hm, h_eq⟩ := exists_toAdele_eq_add_single w h_W
  -- write `x / l = a - c` with `a ∈ E` and `c` in the box
  obtain ⟨a, ha⟩ := (h_uniq (-(toAdele l⁻¹ * x))).exists
  obtain ⟨c, hc, h_a⟩ : ∃ c ∈ closedBall (0 : NumberField.InfinitePlace E → ℂ) R ×ˢ (Ô E : Set (𝔸f E)),
      (toAdele a : 𝔸 E) = c + toAdele l⁻¹ * x :=
    ⟨_, hDC ha, (neg_add_cancel_right _ _).symm⟩
  have h_idem : (Exchange.idemAdele S * (0, singleAdele w s) : 𝔸 E) = (0, singleAdele w s) := by
    refine Prod.ext (by simp) (RestrictedProduct.ext _ _ fun u ↦ ?_)
    change idem S u * singleAdele w s u = singleAdele w s u
    rcases eq_or_ne u w with rfl | hu
    · rw [idem_of_mem hw, one_mul]
    · rw [singleAdele_of_ne hu, mul_zero]
  have h_l : (toAdele l * toAdele l⁻¹ : 𝔸 E) = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hl, map_one]
  refine ⟨toAdele (l * a) + Exchange.idemAdele S * -((0, singleAdele w s) * c), ?_,
    ⟨(l * a, -((0, singleAdele w s) * c)), rfl⟩⟩
  have h_val : (toAdele (l * a) + Exchange.idemAdele S * -((0, singleAdele w s) * c) : 𝔸 E) =
      x + m * c := by
    rw [mul_neg, ← mul_assoc, h_idem, map_mul, h_a, mul_add, ← mul_assoc (toAdele l) (toAdele l⁻¹),
      h_l, one_mul, h_eq]
    ring
  rw [h_val]
  exact hm c hc

/-- `E` is dense at infinity: rational coordinates are dense in real ones. -/
lemma denseRange_Φ : DenseRange (RingHom.pi Φ : E →+* NumberField.InfinitePlace E → ℂ) := by
  classical
  obtain ⟨e, -, he⟩ := exists_mixedEquiv (E := E)
  let β := (NumberField.mixedEmbedding.latticeBasis E).map e
  have hβ (i) : β i = RingHom.pi Φ (NumberField.integralBasis E i) := by
    funext w
    simp [β, he]
  have h_coord : DenseRange (Pi.map fun _ (q : ℚ) ↦ (q : ℝ)) :=
    DenseRange.piMap (ι := Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers E))
      fun _ ↦ Rat.denseRange_cast
  have h_dense := β.equivFun.symm.surjective.denseRange.comp h_coord
    β.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  refine Dense.mono ?_ h_dense
  rintro _ ⟨q, rfl⟩
  refine ⟨∑ i, q i • NumberField.integralBasis E i, ?_⟩
  simp [Module.Basis.equivFun_symm_apply, hβ, map_sum, Rat.smul_def, Pi.map_apply,
    Complex.real_smul, funext_iff]

end New

/-! ## Strong approximation for adelic matrices -/

lemma New.Exchange.denseRange_rat_matrix_add {E m n : Type*} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {S : Set (FinPlace E)} (hS : S.Nonempty) (x : GL n (𝔸 E)) :
    DenseRange fun p : Matrix n m E × Matrix n m (𝔸 E) ↦
      x⁻¹.val * p.1.map toAdele + idemAdele (E := E) S • p.2 := by
  -- entry by entry, then multiply by `x⁻¹`, a continuous surjection
  let f (p : n → m → E × 𝔸 E) : Matrix n m (𝔸 E) :=
    Matrix.of fun i j ↦ toAdele (p i j).1 + idemAdele S * (p i j).2
  have hf : DenseRange f :=
    DenseRange.piMap fun _ : n ↦ DenseRange.piMap fun _ : m ↦ strong_approximation hS
  have h_surj : Function.Surjective fun Z : Matrix n m (𝔸 E) ↦ x⁻¹.val * Z := fun Y ↦
    ⟨x.val * Y, by simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩
  have h_cont : Continuous fun Z : Matrix n m (𝔸 E) ↦ x⁻¹.val * Z := by fun_prop
  refine Dense.mono ?_ (h_surj.denseRange.comp hf h_cont)
  rintro _ ⟨p, rfl⟩
  refine ⟨(.of fun i j ↦ (p i j).1, x⁻¹.val * .of fun i j ↦ (p i j).2), ?_⟩
  have h_split : f p = (Matrix.of fun i j ↦ (p i j).1).map toAdele +
      idemAdele S • Matrix.of fun i j ↦ (p i j).2 := rfl
  change _ = x⁻¹.val * f p
  rw [h_split, Matrix.mul_add, Matrix.mul_smul]
  rfl

/-!
## One-sided Poisson summation on the adeles
-/

section OneSidedPoisson

open MeasureTheory Measure Complex QuotientAddGroup NumberField Finset Circle

namespace New

/-- The Fourier coefficient of the smoothing `z ↦ ∫ η(z + x) F x` factorises. -/
lemma IsDualFamily.quotMean_stdAddChar_mul_integral {E : Type*} [Field E] [NumberField E]
    [IsTotallyComplex E] [PlaceEmbedding E] {F : 𝔸 E → ℝ} (hF : Integrable F)
    {η : C(𝔸 E ⧸ ratAdeles E, ℝ)} (hη_le : ∀ q : 𝔸 E ⧸ ratAdeles E, ‖η q‖ ≤ 1) (ξ : E) :
    (quotMean (ratAdeles E) fun z : 𝔸 E ↦
        stdAddChar E (toAdele ξ * z) * ∫ x : 𝔸 E, (η ↑(z + x) * F x : ℂ)) =
      (quotMean (ratAdeles E) fun z : 𝔸 E ↦ stdAddChar E (toAdele ξ * z) * ofReal (η z)) *
        ∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x) := by
  let ψ (z : 𝔸 E) : ℂ := stdAddChar E (toAdele ξ * z)
  have h_per : IsContPeriodic (ratAdeles E) fun z : 𝔸 E ↦ ψ z * ofReal (η z) := by
    have hψ := isDualFamily_ratAdeles.periodic ξ
    refine ⟨hψ.1.mul (by fun_prop), fun γ hγ z ↦ ?_⟩
    have h : ((γ + z : 𝔸 E) : 𝔸 E ⧸ ratAdeles E) = z := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff γ).2 hγ, zero_add]
    simp only [ψ, h]
    have h2 := hψ.2 γ hγ z
    simp only at h2
    rw [h2]
  -- translation invariance of the mean, shifting by `x`
  have h_shift (x : 𝔸 E) : (quotMean (ratAdeles E) fun z ↦ ψ z * ofReal (η ↑(z + x))) =
      (quotMean (ratAdeles E) fun z ↦ ψ z * ofReal (η z)) * ψ (-x) := by
    have h_ψ (z : 𝔸 E) : ψ z = ψ (-x) * ψ (z + x) := by
      simp only [ψ]
      rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← mul_add, show -x + (z + x) = z by abel]
    have h_fun : (fun z ↦ ψ z * ofReal (η ↑(z + x))) =
        fun z ↦ ψ (-x) * (ψ (z + x) * ofReal (η ↑(z + x))) := by
      funext z
      rw [h_ψ z, mul_assoc]
    have h_tr := quotMean_translate h_per x
    rw [h_fun, quotMean_const_mul, h_tr, mul_comm]
  have h_int : Integrable (fun p : (𝔸 E ⧸ ratAdeles E) × 𝔸 E ↦ ψ p.1.out * η (p.1 + p.2) * F p.2)
      ((addHaarMeasure ⊤).prod volume) :=
    (hF.comp_snd _).ofReal.bdd_mul (c := 1)
      ((isDualFamily_ratAdeles.periodic ξ).integrable_out.aestronglyMeasurable.comp_fst.mul
        (by fun_prop)) (.of_forall fun p ↦ by simpa [ψ, norm_coe] using hη_le _)
  simp only [ψ, quotMean, QuotientAddGroup.mk_add, QuotientAddGroup.out_eq'] at h_shift ⊢
  simp only [← integral_const_mul, ← mul_assoc]
  rw [integral_integral_swap h_int]
  simp only [integral_mul_const, h_shift]

/-- Upper bound for `∫ η F` by the Fourier series on `𝔸 / E`. -/
lemma IsDualFamily.integral_mul_le_of_sum_norm_le {E : Type*} [Field E] [NumberField E]
    [IsTotallyComplex E] [PlaceEmbedding E] {S : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F)
    (hS : ∀ Y : Finset E, ∑ ξ ∈ Y, ‖∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x)‖ ≤ S)
    {η : C(𝔸 E ⧸ ratAdeles E, ℝ)} (hη_nonneg : ∀ q : 𝔸 E ⧸ ratAdeles E, 0 ≤ η q)
    (hη_le : ∀ q : 𝔸 E ⧸ ratAdeles E, ‖η q‖ ≤ 1) :
    ∫ x : 𝔸 E, η x * F x ≤ (∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤) * S := by
  set J : ℝ := ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤ with hJ
  have hJ_nonneg : 0 ≤ J := integral_nonneg hη_nonneg
  let G (z : 𝔸 E) : ℂ := ∫ x : 𝔸 E, η ↑(z + x) * F x
  have hG_per : IsContPeriodic (ratAdeles E) G := by
    refine ⟨continuous_of_dominated (bound := fun x ↦ ‖F x‖)
      (fun z ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul
        hF.ofReal.aestronglyMeasurable)
      (fun z ↦ .of_forall fun x ↦ ?_) hF.norm (.of_forall fun x ↦ by fun_prop), fun γ hγ z ↦ ?_⟩
    · rw [norm_mul, Complex.norm_real, Complex.norm_real]
      exact mul_le_of_le_one_left (norm_nonneg _) (hη_le _)
    · refine integral_congr_ae (.of_forall fun x ↦ ?_)
      have h : ((γ + z + x : 𝔸 E) : 𝔸 E ⧸ ratAdeles E) = (z + x : 𝔸 E) := by
        rw [add_assoc, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff γ).2 hγ, zero_add]
      simp only [h]
  -- the coefficients of `G` are bounded by `J` times the Fourier transform of `F`
  let a (ξ : E) : ℂ := quotMean (ratAdeles E) fun z : 𝔸 E ↦ stdAddChar E (toAdele ξ * z) * G z
  have h_a (ξ : E) : ‖a ξ‖ ≤ J * ‖∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x)‖ := by
    simp only [a, G]
    rw [quotMean_stdAddChar_mul_integral hF hη_le ξ, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun q ↦ ?_))
    simp only [QuotientAddGroup.out_eq']
    rw [norm_mul, norm_coe, one_mul, Complex.norm_real, Real.norm_of_nonneg (hη_nonneg q)]
  have h_sum_le (Y : Finset E) : ∑ ξ ∈ Y, ‖a ξ‖ ≤ J * S :=
    calc ∑ ξ ∈ Y, ‖a ξ‖
        ≤ ∑ ξ ∈ Y, J * ‖∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x)‖ :=
          sum_le_sum fun ξ _ ↦ h_a ξ
      _ ≤ J * S := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hS Y) hJ_nonneg
  have h_summ : Summable fun ξ ↦ ‖a ξ‖ := summable_of_sum_le (fun _ ↦ norm_nonneg _) h_sum_le
  have h_inv : HasSum (fun ξ : E ↦ (stdAddChar E (toAdele (-ξ) * 0) : ℂ) * a ξ) (G 0) :=
    isDualFamily_ratAdeles.fourier_inversion hG_per h_summ.of_norm (fun _ ↦ rfl) 0
  have h_G : ‖G 0‖ ≤ J * S := by
    have h_one (ξ : E) : (stdAddChar E (toAdele (-ξ) * 0) : ℂ) * a ξ = a ξ := by
      rw [mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
    simp only [h_one] at h_inv
    rw [← h_inv.tsum_eq]
    exact (norm_tsum_le_tsum_norm h_summ).trans (h_summ.tsum_le_of_sum_le h_sum_le)
  have h_re : (G 0).re = ∫ x : 𝔸 E, η x * F x := by
    simp only [G, zero_add, ← ofReal_mul]
    rw [integral_complex_ofReal, ofReal_re]
  exact h_re ▸ (re_le_norm _).trans h_G

/-- Lower bound for `∫ η F`: cut the adeles into translates of a fundamental domain. -/
lemma IsDualFamily.mul_le_integral_mul_of_le_sum {E : Type*} [Field E] [NumberField E]
    [IsTotallyComplex E] [PlaceEmbedding E] {c : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F)
    (hF_nonneg : 0 ≤ F) {T : Finset (ratAdeles E)} {η : C(𝔸 E ⧸ ratAdeles E, ℝ)}
    (hη_nonneg : ∀ q : 𝔸 E ⧸ ratAdeles E, 0 ≤ η q) (hη_le : ∀ q : 𝔸 E ⧸ ratAdeles E, ‖η q‖ ≤ 1)
    (hη_pos : 0 < ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤)
    (hη_supp : ∀ x : 𝔸 E, η x ≠ 0 → ∃ u : 𝔸 E, x - u ∈ ratAdeles E ∧ c ≤ ∑ t ∈ T, F (t + u)) :
    (∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤) * c ≤ ∫ x : 𝔸 E, η x * F x := by
  have h_int : Integrable (fun x : 𝔸 E ↦ η x * F x) :=
    hF.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x ↦ hη_le x)
  have h_nonneg (x : 𝔸 E) : 0 ≤ η x * F x := mul_nonneg (hη_nonneg x) (hF_nonneg x)
  rcases lt_or_ge c 0 with hc | hc
  · exact (mul_nonpos_of_nonneg_of_nonpos hη_pos.le hc.le).trans (integral_nonneg h_nonneg)
  have : Countable (ratAdeles E) := countable_of_Lindelof_of_discrete
  obtain ⟨D, hD, h_one, h_eq⟩ := exists_addQuotMeasure_eq_restrict (ratAdeles E)
    (volume : Measure (𝔸 E))
  have : IsFiniteMeasure (volume.restrict D) := by
    rw [← h_eq]
    infer_instance
  have h_per (γ : 𝔸 E) (hγ : γ ∈ ratAdeles E) (x : 𝔸 E) :
      η ((γ + x : 𝔸 E) : 𝔸 E ⧸ ratAdeles E) = η x := by
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff γ).2 hγ, zero_add]
  -- the mean of `η` is its integral over the domain
  have h_J : ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤ = ∫ x in D, η x := by
    have h := average_quotMeasure_eq_quotMean (ratAdeles E) volume (F := fun y ↦ ofReal (η y))
      ⟨by fun_prop, fun γ hγ x ↦ by beta_reduce; rw [h_per γ hγ x]⟩
    rw [average_eq_integral, h_eq] at h
    simp only [quotMean, QuotientAddGroup.out_eq', integral_complex_ofReal] at h
    exact (ofReal_inj.1 h).symm
  have hη_int : Integrable (fun x : 𝔸 E ↦ η x) (volume.restrict D) :=
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x ↦ hη_le x)
  have h_shift (γ : ratAdeles E) :
      AEMeasurable (fun x : 𝔸 E ↦ ENNReal.ofReal (η x * F (γ + x))) (volume.restrict D) := by
    refine (AEMeasurable.mul (Continuous.aemeasurable (by fun_prop)) ?_).ennreal_ofReal
    exact (hF.comp_add_left (γ : 𝔸 E)).aemeasurable.restrict
  have h_fold : ∫⁻ x : 𝔸 E, ENNReal.ofReal (η x * F x) =
      ∫⁻ x in D, ∑' γ : ratAdeles E, ENNReal.ofReal (η x * F (γ + x)) := by
    rw [lintegral_eq_tsum_addTile (H := ratAdeles E) hD h_one, lintegral_tsum h_shift]
    refine tsum_congr fun γ ↦ lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (η ((γ + x : 𝔸 E) : 𝔸 E ⧸ ratAdeles E) * F (γ + x)) = _
    rw [h_per γ γ.2]
  have h_point (x : 𝔸 E) : ENNReal.ofReal (η x * c) ≤
      ∑' γ : ratAdeles E, ENNReal.ofReal (η x * F (γ + x)) := by
    rcases eq_or_ne (η x) 0 with h0 | h0
    · simp [h0]
    obtain ⟨u, hux, hu⟩ := hη_supp x h0
    have h_mem : u - x ∈ ratAdeles E := by
      rw [← neg_sub]
      exact neg_mem hux
    let d : ratAdeles E := ⟨u - x, h_mem⟩
    calc ENNReal.ofReal (η x * c)
        ≤ ENNReal.ofReal (∑ t ∈ T, η x * F (t + u)) := by
          rw [← mul_sum]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu (hη_nonneg x))
      _ = ∑ t ∈ T, ENNReal.ofReal (η x * F (t + u)) :=
          ENNReal.ofReal_sum_of_nonneg fun t _ ↦ mul_nonneg (hη_nonneg x) (hF_nonneg _)
      _ = ∑ γ ∈ T.map (addRightEmbedding d), ENNReal.ofReal (η x * F (γ + x)) := by
          rw [sum_map]
          refine sum_congr rfl fun t _ ↦ ?_
          have h : ((addRightEmbedding d t : ratAdeles E) : 𝔸 E) + x = t + u := by
            change (t : 𝔸 E) + (u - x) + x = t + u
            abel
          rw [h]
      _ ≤ ∑' γ : ratAdeles E, ENNReal.ofReal (η x * F (γ + x)) := ENNReal.sum_le_tsum _
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg h_nonneg)).1 ?_
  rw [h_J, ← integral_mul_const,
    ofReal_integral_eq_lintegral_ofReal h_int (.of_forall h_nonneg),
    ofReal_integral_eq_lintegral_ofReal (hη_int.mul_const c)
      (.of_forall fun x ↦ mul_nonneg (hη_nonneg x) hc), h_fold]
  exact lintegral_mono h_point

/-- One-sided Poisson summation: if `F ≥ 0` is lower semicontinuous at the points of `T ⊆ E` and `S`
bounds the finite sums of `‖F̂‖` over `E`, then `∑_{t ∈ T} F t ≤ S`. -/
lemma IsDualFamily.sum_le_of_fourier {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E]
    [PlaceEmbedding E] {S : ℝ} {F : 𝔸 E → ℝ} (hF : Integrable F) (hF_nonneg : 0 ≤ F)
    (T : Finset (ratAdeles E)) (hT : ∀ t ∈ T, LowerSemicontinuousAt F t)
    (hS : ∀ Y : Finset E, ∑ ξ ∈ Y, ‖∫ x : 𝔸 E, stdAddChar E (toAdele ξ * -x) * ofReal (F x)‖ ≤ S) :
    ∑ t ∈ T, F t ≤ S := by
  refine le_of_forall_lt_imp_le_of_dense fun m hm ↦ ?_
  have h_lsc : LowerSemicontinuousAt (fun y : 𝔸 E ↦ ∑ t ∈ T, F (t + y)) 0 :=
    lowerSemicontinuousAt_sum fun t ht ↦ .comp (by simpa using hT t ht) (by fun_prop)
  obtain ⟨W, hW_sub, hW_open, hW_zero⟩ := mem_nhds_iff.1 (h_lsc m (by simpa using hm))
  -- a bump at the origin of `𝔸 / E`, supported in the image of `W`
  have h_img : IsOpen ((QuotientAddGroup.mk : 𝔸 E → 𝔸 E ⧸ ratAdeles E) '' W) :=
    isOpenMap_coe W hW_open
  have h_disj : Disjoint ((QuotientAddGroup.mk : 𝔸 E → 𝔸 E ⧸ ratAdeles E) '' W)ᶜ {0} :=
    Set.disjoint_singleton_right.2 fun h ↦ h ⟨0, hW_zero, QuotientAddGroup.mk_zero _⟩
  obtain ⟨η, hη_out, hη_one, hη_mem⟩ :=
    exists_continuous_zero_one_of_isClosed h_img.isClosed_compl isClosed_singleton h_disj
  have hη_nonneg (q : 𝔸 E ⧸ ratAdeles E) : 0 ≤ η q := (hη_mem q).1
  have hη_le (q : 𝔸 E ⧸ ratAdeles E) : ‖η q‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hη_nonneg q)]
    exact (hη_mem q).2
  have hη_supp (x : 𝔸 E) (hx : η x ≠ 0) :
      ∃ u : 𝔸 E, x - u ∈ ratAdeles E ∧ m ≤ ∑ t ∈ T, F (t + u) := by
    obtain ⟨u, hu, hux⟩ : (x : 𝔸 E ⧸ ratAdeles E) ∈ QuotientAddGroup.mk '' W :=
      by_contra fun h ↦ hx (hη_out h)
    exact ⟨u, eq_iff_sub_mem.1 hux.symm, (hW_sub hu).le⟩
  set J : ℝ := ∫ q : 𝔸 E ⧸ ratAdeles E, η q ∂addHaarMeasure ⊤
  have hJ_pos : 0 < J := η.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (.of_compactSpace _) hη_nonneg (by simp [hη_one rfl])
  refine le_of_mul_le_mul_left ?_ hJ_pos
  exact (mul_le_integral_mul_of_le_sum hF hF_nonneg hη_nonneg hη_le hJ_pos hη_supp).trans
    (integral_mul_le_of_sum_norm_le hF hS hη_nonneg hη_le)

end New
end OneSidedPoisson

/-!
## The inverse different in self-adjoint adeles is compact and open
-/

section Codifferent

open NumberField AddSubgroup AddChar MeasureTheory Measure New Ideal

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- Self-adjoint finite adeles `z` with `M z` in the inverse different. -/
def New.selfAdjointCodifferent (M : 𝔸f E) : AddSubgroup (selfAdjoint (𝔸f E)) where
  carrier := {z : selfAdjoint (𝔸f E) | ∀ x ∈ Ô E, ψf E (M * z * x) = 1}
  zero_mem' := fun x _ ↦ by
    rw [ZeroMemClass.coe_zero, mul_zero, zero_mul, map_zero_eq_one]
  add_mem' := fun ha hb x hx ↦ by
    rw [AddSubgroup.coe_add, mul_add, add_mul, map_add_eq_mul, ha x hx, hb x hx, mul_one]
  neg_mem' := fun ha x hx ↦ by
    rw [NegMemClass.coe_neg, mul_neg, neg_mul, map_neg_eq_inv, ha x hx, inv_one]

lemma New.isOpen_selfAdjointCodifferent (M : 𝔸f E) : (selfAdjointCodifferent E M).IsOpen := by
  have h_open : IsOpen {z : selfAdjoint (𝔸f E) | M * z ∈ Ô E} :=
    isOpen_Ô.preimage (by fun_prop)
  have h_sub : {z : selfAdjoint (𝔸f E) | M * z ∈ Ô E} ⊆ selfAdjointCodifferent E M :=
    fun z hz x hx ↦ ψf_eq_one_of_mem (mul_mem hz hx)
  have h_zero : (0 : selfAdjoint (𝔸f E)) ∈ {z : selfAdjoint (𝔸f E) | M * z ∈ Ô E} := by
    simp
  exact AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (h_open.mem_nhds h_zero) h_sub)

lemma New.isCompact_selfAdjointCodifferent {M : 𝔸f E} (hM : IsUnit M) :
    IsCompact (selfAdjointCodifferent E M : Set (selfAdjoint (𝔸f E))) := by
  -- one nonzero element `d` of the different bounds the whole group
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (differentIdeal_ne_bot : differentIdeal ℤ (𝓞 E) ≠ ⊥)
  have h_d : IsUnit (algebraMap E (𝔸f E) d) := (IsUnit.mk0 (d : E) (by simpa using hd0)).map _
  obtain ⟨k, hk⟩ := h_d.mul hM
  have h_compact : IsCompact ((fun y : 𝔸f E ↦ (↑k⁻¹ : 𝔸f E) * y) '' (Ô E : Set (𝔸f E))) :=
    isCompact_Ô.image (continuous_const.mul continuous_id)
  have h_sa : IsClosed (selfAdjoint (𝔸f E) : Set (𝔸f E)) := isClosed_eq continuous_star continuous_id
  refine (h_sa.isClosedEmbedding_subtypeVal.isCompact_preimage h_compact).of_isClosed_subset
    (AddSubgroup.isClosed_of_isOpen (selfAdjointCodifferent E M)
      (isOpen_selfAdjointCodifferent E M)) fun z hz ↦ ?_
  have h_dual (u : 𝔸f E) (hu : u ∈ Ô E) : ψf E (u * (M * z)) = 1 := by
    rw [mul_comm]
    exact hz u hu
  have h_mem := forall_ψf_mul_eq_one_iff.1 h_dual d hd
  refine ⟨(k : 𝔸f E) * z, ?_, k.inv_mul_cancel_left _⟩
  change (k : 𝔸f E) * (z : 𝔸f E) ∈ Ô E
  rw [hk, mul_assoc]
  exact h_mem

/-- The Haar measure with `selfAdjointCodifferent E 1` of mass one. -/
noncomputable instance : MeasureSpace (selfAdjoint (𝔸f E)) where
  volume := addHaarMeasure ⟨⟨selfAdjointCodifferent E 1,
    isCompact_selfAdjointCodifferent E isUnit_one⟩,
    ⟨0, mem_interior.2 ⟨selfAdjointCodifferent E 1, subset_rfl,
      isOpen_selfAdjointCodifferent E 1, zero_mem _⟩⟩⟩

instance : IsAddHaarMeasure (volume : Measure (selfAdjoint (𝔸f E))) :=
  isAddHaarMeasure_addHaarMeasure _

@[simp]
lemma New.volume_selfAdjointCodifferent_one :
    volume (selfAdjointCodifferent E 1 : Set (selfAdjoint (𝔸f E))) = 1 :=
  addHaarMeasure_self

end Codifferent
