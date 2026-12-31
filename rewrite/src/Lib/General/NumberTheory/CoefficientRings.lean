import Lib.General.Algebra.AdicCompletion
import Lib.General.Algebra.FittingIdealsAndLengths

/-!
# ℓ-adic coefficient rings, and length as a base-`q` logarithm

Models. A coefficient ring is the closed unit disc of a finite Galois extension `K` of `ℚ_ℓ`.
Its elements are coordinate vectors in a basis of `K`; on the disc the coordinates are bounded, so
after one multiplication by `ℓ ^ N` they are `ℓ`-adic integers. A module of length `n` over an
`ℓ`-adic integer ring with `q` residues is a set with `q ^ n` points: length is `log_q` of the
number of points.
-/

-- These instances on subalgebras get priority 10, so that other instances are tried first.
open Subalgebra in
attribute [instance 10] instSMulSubtypeMem instMulActionSubtypeMem moduleLeft
  instDistribMulActionSubtypeMem instSMulWithZeroSubtypeMem instMulActionWithZeroSubtypeMem

namespace New

open PadicInt IsDiscreteValuationRing NeZero IsLocalRing Module IntermediateField minpoly Finite Nat
open scoped Submodule

variable {R : Type*} (ℓ : ℕ) [ThePrime ℓ] {X Y : Type} [CommRing R]

/-! ### Counting points of a module -/

/-- A nonzero Artinian module over a discrete valuation ring has a nonzero vector killed by the
maximal ideal: multiply any `y ≠ 0` by the uniformiser until just before it vanishes. -/
lemma exists_ne_zero_of_maximalIdeal_smul [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup X] [Module R X] [IsArtinian R X] [Nontrivial X] :
    ∃ x : X, x ≠ 0 ∧ ∀ r ∈ maximalIdeal R, r • x = 0 := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  obtain ⟨y, hy⟩ := exists_ne (0 : X)
  -- the descending chain `R ϖⁿ y` stops, and then `(1 - r ϖ) ϖⁿ y = 0`
  have h_nil : ∃ m : ℕ, ϖ ^ m • y = 0 := by
    let f : ℕ →o (Submodule R X)ᵒᵈ :=
      ⟨fun n ↦ OrderDual.toDual (R ∙ (ϖ ^ n • y)), monotone_nat_of_le_succ fun n ↦ by
        change R ∙ (ϖ ^ (n + 1) • y) ≤ R ∙ (ϖ ^ n • y)
        rw [pow_succ', mul_smul]
        exact (Submodule.span_singleton_le_iff_mem _ _).2
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))⟩
    obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
    have h_eq : R ∙ (ϖ ^ n • y) = R ∙ (ϖ ^ (n + 1) • y) := hn (n + 1) (Nat.le_succ n)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
      (h_eq ▸ Submodule.mem_span_singleton_self (ϖ ^ n • y))
    have h_unit : IsUnit (1 - r * ϖ) := isUnit_one_sub_self_of_mem_nonunits _
      fun h ↦ hϖ.not_isUnit (isUnit_of_mul_isUnit_right h)
    refine ⟨n, h_unit.smul_eq_zero.1 ?_⟩
    rw [sub_smul, one_smul, mul_smul, smul_smul ϖ, ← pow_succ', hr, sub_self]
  have h_pos : Nat.find h_nil ≠ 0 := fun h ↦ hy (by simpa [h] using Nat.find_spec h_nil)
  refine ⟨ϖ ^ (Nat.find h_nil - 1) • y, Nat.find_min h_nil (by omega), fun r hr ↦ ?_⟩
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hr
  obtain ⟨s, rfl⟩ := hr
  rw [mul_smul, smul_smul ϖ, ← pow_succ',
    show Nat.find h_nil - 1 + 1 = Nat.find h_nil by omega, Nat.find_spec h_nil, smul_zero]

/-- A module of length `n` over a discrete valuation ring with `q` residues has `q ^ n` points:
split off one line `R x ≅ R / 𝔪` at a time. -/
lemma finite_and_card_of_length_eq [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] (n : ℕ) :
    ∀ (X : Type) [AddCommGroup X] [Module R X], length R X = n →
      Finite X ∧ Nat.card X = Nat.card (ResidueField R) ^ n := by
  induction n with
  | zero =>
    intro X _ _ h
    have : Subsingleton X := length_eq_zero_iff.1 (by simpa using h)
    exact ⟨inferInstance, by simp [Nat.card_unique]⟩
  | succ n ih =>
    intro X _ _ h
    have : Nontrivial X := by
      by_contra h_triv
      rw [not_nontrivial_iff_subsingleton] at h_triv
      rw [length_eq_zero_iff.2 h_triv] at h
      exact absurd h.symm (by exact_mod_cast Nat.succ_ne_zero n)
    have h_fin : IsFiniteLength R X := length_ne_top_iff.1 (h ▸ ENat.coe_ne_top _)
    have : IsArtinian R X := (isFiniteLength_iff_isNoetherian_isArtinian.1 h_fin).2
    obtain ⟨x, hx, h_kill⟩ := exists_ne_zero_of_maximalIdeal_smul (R := R) (X := X)
    have h_ker : LinearMap.ker (LinearMap.toSpanSingleton R X x) = maximalIdeal R := by
      refine ((maximalIdeal.isMaximal R).eq_of_le (fun h_top ↦ hx ?_) fun r hr ↦ ?_).symm
      · simpa using (Ideal.eq_top_iff_one _).1 h_top
      · simpa using h_kill r hr
    let e : ResidueField R ≃ₗ[R] (R ∙ x) :=
      (Submodule.quotEquivOfEq _ _ h_ker.symm).trans
        ((LinearMap.toSpanSingleton R X x).quotKerEquivRange.trans
          (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton R X x)))
    have h_line : length R (R ∙ x) = 1 := by
      have : IsSimpleModule R (R ⧸ maximalIdeal R) :=
        isSimpleModule_iff_isCoatom.2 (maximalIdeal.isMaximal R).out
      exact e.length_eq.symm.trans (length_eq_one R (R ⧸ maximalIdeal R))
    have h_add := length_eq_add_of_exact (R ∙ x).subtype (R ∙ x).mkQ
      (R ∙ x).injective_subtype (R ∙ x).mkQ_surjective (LinearMap.exact_subtype_mkQ _)
    have h_quot : length R (X ⧸ R ∙ x) = n := by
      rw [h, h_line, Nat.cast_succ, add_comm] at h_add
      exact (WithTop.add_left_cancel ENat.one_ne_top h_add).symm
    obtain ⟨h_quot_fin, h_card⟩ := ih _ h_quot
    have : Finite (R ∙ x) := Finite.of_equiv _ e.toEquiv
    have : Finite (R ∙ x).toAddSubgroup := this
    have : Finite (X ⧸ (R ∙ x).toAddSubgroup) := h_quot_fin
    refine ⟨Finite.of_equiv _ (R ∙ x).toAddSubgroup.addGroupEquivQuotientProdAddSubgroup.symm, ?_⟩
    rw [(R ∙ x).card_eq_card_quotient_mul_card, h_card, ← Nat.card_congr e.toEquiv]
    ring

/-- A finite-length module over an `ℓ`-adic integer ring has `#k ^ length` elements. -/
lemma card_eq_pow_length [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    (hX : length R X < ⊤) :
    Nat.card X = Nat.card (ResidueField R) ^ (length R X).lift hX := by
  have : Finite (ResidueField R) := Ring.HasFiniteQuotients.finiteQuotient (not_a_field R)
  exact (finite_and_card_of_length_eq _ X (ENat.coe_lift _ hX).symm).2

/-- The residue field of an ℓ-adic integer ring is finite. -/
lemma PadicIntegerRing.finite_residueField [PadicIntegerRing R ℓ] : Finite (ResidueField R) :=
  Ring.HasFiniteQuotients.finiteQuotient (not_a_field R)

/-- An infinite module over an `ℓ`-adic integer ring has infinite length. -/
lemma length_eq_top_of_infinite [PadicIntegerRing R ℓ] [AddCommGroup Y] [Module R Y]
    [Infinite Y] : length R Y = ⊤ := by
  have : Finite (ResidueField R) := PadicIntegerRing.finite_residueField ℓ
  by_contra h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  have : Finite Y := (finite_and_card_of_length_eq n Y hn.symm).1
  exact not_finite Y

/-- For a finite module the length is the logarithm, in base `#k`, of the number of points. -/
lemma length_eq_log_card [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X] [Finite X] :
    length R X = Nat.log (Nat.card (ResidueField R)) (Nat.card X) := by
  have : Finite (ResidueField R) := PadicIntegerRing.finite_residueField ℓ
  have hX : length R X < ⊤ := length_ne_top.lt_top
  rw [card_eq_pow_length ℓ hX, Nat.log_pow Finite.one_lt_card, ENat.coe_lift]

lemma length_le_of_card_le [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [Finite X] (h_card : Nat.card X ≤ Nat.card Y) :
    length R X ≤ length R Y := by
  have : Finite Y := Nat.finite_of_card_ne_zero (Nat.card_pos.trans_le h_card).ne'
  rw [length_eq_log_card ℓ (X := X), length_eq_log_card ℓ (X := Y)]
  exact_mod_cast Nat.log_mono_right h_card

lemma length_le_of_card_dvd [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (h_card : Nat.card X ∣ Nat.card Y) : length R X ≤ length R Y := by
  cases finite_or_infinite Y
  · have : Finite X := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' h_card)
    exact length_le_of_card_le ℓ (Nat.le_of_dvd Nat.card_pos h_card)
  · rw [length_eq_top_of_infinite ℓ (Y := Y)]; exact le_top

lemma length_le_of_card_dvd_or_le [PadicIntegerRing R ℓ] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
    (h_card : Nat.card X ∣ Nat.card Y ∨ (Nat.card X ≤ Nat.card Y ∧ Finite X)) :
    length R X ≤ length R Y := by
  rcases h_card with h | ⟨h, _⟩
  exacts [length_le_of_card_dvd ℓ h, length_le_of_card_le ℓ h]

/-! ### Coefficient rings: coordinate vectors in the unit disc -/

/-- The coefficient rings at ℓ: for a finite Galois extension `K` of `ℚ_ℓ` inside `ℚ̄_ℓ`, the
elements of `K` of norm at most 1, as a `ℤ_ℓ`-subalgebra of `ℚ̄_ℓ`. -/
abbrev CoeffRing : Type :=
  Set.range fun K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦
    ⟨NormedField.valuation.integer.toSubsemiring, fun r : ℤ_[ℓ] ↦
        (norm_algebraMap' (PadicAlgCl ℓ) (r : ℚ_[ℓ])).trans_le r.2⟩ ⊓
      K.toSubalgebra.restrictScalars ℤ_[ℓ]

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}

instance : FaithfulSMul ℤ_[ℓ] (PadicAlgCl ℓ) := .trans ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)

lemma CoeffRing.exists_mem_iff (O : CoeffRing ℓ) :
    ∃ K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
      ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField := by
  obtain ⟨_, K, rfl⟩ := O
  exact ⟨K, fun x ↦ Iff.rfl⟩

@[simp]
lemma CoeffRing.norm_le_one (x : ↑O) : ‖x.val‖ ≤ 1 := by
  obtain ⟨K, hK⟩ := CoeffRing.exists_mem_iff O
  exact ((hK _).1 x.2).1

/-- All conjugates of an element of `ℚ̄_ℓ` have the same norm. -/
lemma norm_eq_of_aeval_minpoly_eq_zero {x y : PadicAlgCl ℓ}
    (hy : Polynomial.aeval y (minpoly ℚ_[ℓ] x) = 0) : ‖y‖ = ‖x‖ := by
  have hx : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  have h : minpoly ℚ_[ℓ] x = minpoly ℚ_[ℓ] y :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hy (minpoly.monic hx)
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  unfold spectralNorm
  rw [h]

/-- An element of the unit disc of `ℚ̄_ℓ` is integral over `ℤ_ℓ`: its minimal polynomial is the
product of `X - y` over conjugates `y`, all in the disc. -/
lemma isIntegral_padicInt_of_norm_le_one {x : PadicAlgCl ℓ} (hx : ‖x‖ ≤ 1) :
    IsIntegral ℤ_[ℓ] x := by
  have h_monic : (minpoly ℚ_[ℓ] x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  set Q := (minpoly ℚ_[ℓ] x).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) with hQ
  let D := (NormedField.valuation (K := PadicAlgCl ℓ)).integer
  have h_lifts : Q ∈ Polynomial.lifts D.subtype := by
    rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic (h_monic.map _)]
    refine Multiset.prod_induction (· ∈ Polynomial.lifts D.subtype) _
      (fun a b ha hb ↦ mul_mem ha hb) (one_mem _) fun f hf ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hf
    have h_root : Polynomial.aeval y (minpoly ℚ_[ℓ] x) = 0 := by
      rw [← Polynomial.aeval_map_algebraMap (PadicAlgCl ℓ), ← hQ,
        Polynomial.coe_aeval_eq_eval]
      exact Polynomial.isRoot_of_mem_roots hy
    have hy_le : y ∈ D := by
      change ‖y‖₊ ≤ 1
      rw [← NNReal.coe_le_coe, coe_nnnorm, norm_eq_of_aeval_minpoly_eq_zero h_root]
      exact hx
    exact (Polynomial.mem_lifts _).2 ⟨Polynomial.X - Polynomial.C ⟨y, hy_le⟩, by simp⟩
  have h_coeff (n : ℕ) : ‖(minpoly ℚ_[ℓ] x).coeff n‖ ≤ 1 := by
    obtain ⟨a, ha⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h_lifts n
    have h_a : ‖(a : PadicAlgCl ℓ)‖ ≤ 1 := by
      have : ‖(a : PadicAlgCl ℓ)‖₊ ≤ 1 := a.2
      exact_mod_cast this
    rw [← norm_algebraMap' (PadicAlgCl ℓ), ← Polynomial.coeff_map, ← hQ, ← ha]
    exact h_a
  have h_int : minpoly ℚ_[ℓ] x ∈ Polynomial.lifts (algebraMap ℤ_[ℓ] ℚ_[ℓ]) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n ↦ ⟨⟨_, h_coeff n⟩, rfl⟩
  obtain ⟨q, hq_map, -, hq_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic h_int h_monic
  refine ⟨q, hq_monic, ?_⟩
  change Polynomial.aeval x q = 0
  rw [← Polynomial.aeval_map_algebraMap ℚ_[ℓ], hq_map, minpoly.aeval]

/-- A coefficient ring is a finite `ℤ_ℓ`-module: in a `ℚ_ℓ`-basis of `K` the coordinates of the
elements of the disc are bounded. -/
instance : Module.Finite ℤ_[ℓ] O := by
  obtain ⟨K, hK⟩ := CoeffRing.exists_mem_iff O
  let V : Submodule ℚ_[ℓ] (PadicAlgCl ℓ) := K.toIntermediateField.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[ℓ] V :=
    (inferInstance : FiniteDimensional ℚ_[ℓ] K.toIntermediateField)
  let b := Module.finBasis ℚ_[ℓ] V
  let f : Fin (finrank ℚ_[ℓ] V) → (V →L[ℚ_[ℓ]] ℚ_[ℓ]) := fun i ↦
    (b.coord i).toContinuousLinearMap
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ i, ‖f i‖) hℓ
  let g : Fin (finrank ℚ_[ℓ] V) → PadicAlgCl ℓ := fun i ↦
    ((ℓ : ℚ_[ℓ]) ^ N)⁻¹ • (b i : PadicAlgCl ℓ)
  have h_le : O.val.toSubmodule ≤ Submodule.span ℤ_[ℓ] (Set.range g) := by
    intro x hx
    obtain ⟨h_norm, h_mem⟩ := (hK x).1 hx
    let v : V := ⟨x, h_mem⟩
    have h_bound (i) : ‖(ℓ : ℚ_[ℓ]) ^ N * b.repr v i‖ ≤ 1 := by
      have h1 : ‖b.repr v i‖ ≤ (ℓ : ℝ) ^ N :=
        calc ‖b.repr v i‖ = ‖f i v‖ := rfl
          _ ≤ ‖f i‖ * ‖v‖ := (f i).le_opNorm v
          _ ≤ ‖f i‖ * 1 := mul_le_mul_of_nonneg_left h_norm (norm_nonneg _)
          _ ≤ (ℓ : ℝ) ^ N := by
              rw [mul_one]
              exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j))
                (Finset.mem_univ i)).trans hN.le
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
      exact (inv_mul_le_one₀ (by positivity)).2 h1
    have h_sum : x = ∑ i, (⟨_, h_bound i⟩ : ℤ_[ℓ]) • g i := by
      have h_repr : ∑ i, b.repr v i • (b i : PadicAlgCl ℓ) = x := by
        simpa using congrArg V.subtype (b.sum_repr v)
      conv_lhs => rw [← h_repr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h_ne : (ℓ : ℚ_[ℓ]) ^ N ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
      change b.repr v i • (b i : PadicAlgCl ℓ) =
        (⟨_, h_bound i⟩ : ℤ_[ℓ]) • (((ℓ : ℚ_[ℓ]) ^ N)⁻¹ • (b i : PadicAlgCl ℓ))
      rw [← algebraMap_smul ℚ_[ℓ] (⟨_, h_bound i⟩ : ℤ_[ℓ]), smul_smul]
      congr 1
      change _ = ((ℓ : ℚ_[ℓ]) ^ N * b.repr v i) * ((ℓ : ℚ_[ℓ]) ^ N)⁻¹
      rw [mul_comm, inv_mul_cancel_left₀ h_ne]
    rw [h_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact .of_fg ((Submodule.fg_span (Set.finite_range g)).of_le h_le)

/-- In a coefficient ring, x divides y exactly when the norm of y is at most the norm of x. -/
lemma CoeffRing.dvd_iff_norm_le (x y : ↑O) : x ∣ y ↔ ‖y.val‖ ≤ ‖x.val‖ := by
  obtain ⟨K, hK⟩ := CoeffRing.exists_mem_iff O
  constructor
  · rintro ⟨c, rfl⟩
    change ‖x.val * c.val‖ ≤ ‖x.val‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (CoeffRing.norm_le_one c)
  intro h
  by_cases hx : x.val = 0
  · rw [hx, norm_zero, norm_le_zero_iff] at h
    exact ⟨0, Subtype.ext (by simp [h])⟩
  have h_mem : y.val / x.val ∈ O.val := by
    refine (hK _).2 ⟨?_, div_mem ((hK _).1 y.2).2 ((hK _).1 x.2).2⟩
    rw [norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)
  exact ⟨⟨_, h_mem⟩, Subtype.ext (mul_div_cancel₀ _ hx).symm⟩

/-- A coefficient ring is a discrete valuation ring: Noetherian, its elements are ordered by
divisibility, and `ℓ` is a nonzero non-unit. -/
instance : DVR O :=
  have : IsNoetherianRing O := .of_finite ℤ_[ℓ] O
  have h_total (x y : ↑O) : x ∣ y ∨ y ∣ x := by
    simp only [CoeffRing.dvd_iff_norm_le]; exact le_total _ _
  have : ValuationRing O := ValuationRing.iff_dvd_total.2 ⟨h_total⟩
  { not_a_field' := fun h ↦ by
      have h_mem : (ℓ : ↑O) ∈ maximalIdeal O := by
        refine (mem_maximalIdeal _).2 fun hu ↦ ?_
        have h1 := (CoeffRing.dvd_iff_norm_le _ _).1 (isUnit_iff_dvd_one.1 hu)
        have h2 : ‖((ℓ : ↑O) : PadicAlgCl ℓ)‖ < 1 := by
          push_cast; exact norm_p_lt_one (p := ℓ)
        exact absurd (h1.trans_lt h2) (by simp)
      rw [h, Ideal.mem_bot] at h_mem
      have : ((ℓ : ↑O) : PadicAlgCl ℓ) = 0 := by rw [h_mem]; rfl
      push_cast at this
      exact (Fact.out : ℓ.Prime).ne_zero (Nat.cast_eq_zero.1 this) }

lemma CoeffRing.exists_mem_of_mem_adjoin (s : Finset (PadicAlgCl ℓ)) :
    ∃ O : CoeffRing ℓ, ∀ x ∈ adjoin ℚ_[ℓ] s, ‖x‖ ≤ 1 → x ∈ O.val := by
  let K := FiniteGaloisIntermediateField.adjoin ℚ_[ℓ] (s : Set (PadicAlgCl ℓ))
  have h_le : adjoin ℚ_[ℓ] (s : Set (PadicAlgCl ℓ)) ≤ K.toIntermediateField :=
    le_normalClosure _
  exact ⟨⟨_, K, rfl⟩, fun x hx h_norm ↦ ⟨h_norm, h_le hx⟩⟩

instance : ContinuousSMul ℤ_[ℓ] (PadicAlgCl ℓ) := by
  refine continuousSMul_of_algebraMap _ _ ?_
  rw [show ⇑(algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) =
      fun z : ℤ_[ℓ] ↦ algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (z : ℚ_[ℓ]) from
    funext fun z ↦ IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ) z]
  exact (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).comp continuous_subtype_val

/-- A coefficient ring is compact: it is the set of values of `∑ cᵢ gᵢ` for `c ∈ ℤ_ℓⁿ`. -/
instance : CompactSpace O := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := ℤ_[ℓ]) (M := O)
  let F : (Fin n → ℤ_[ℓ]) → O := fun c ↦ ∑ i, c i • g i
  have hF : Continuous F :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have h_surj : Function.Surjective F := fun x ↦
    (Submodule.mem_span_range_iff_exists_fun ℤ_[ℓ]).1 (hg ▸ Submodule.mem_top)
  exact ⟨h_surj.range_eq ▸ isCompact_range hF⟩

/-- The coefficient rings are directed by inclusion: take the compositum of the two fields. -/
instance : IsDirectedOrder (CoeffRing ℓ) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨_, K, rfl⟩ := a
  obtain ⟨_, L, rfl⟩ := b
  exact ⟨⟨_, K ⊔ L, rfl⟩, fun x hx ↦ ⟨hx.1, (le_sup_left : K ≤ K ⊔ L) hx.2⟩,
    fun x hx ↦ ⟨hx.1, (le_sup_right : L ≤ K ⊔ L) hx.2⟩⟩

lemma CoeffRing.eventually_mem {x : PadicAlgCl ℓ} (hx : ‖x‖ ≤ 1) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, x ∈ O.val := by
  obtain ⟨O, hO⟩ := exists_mem_of_mem_adjoin {x}
  filter_upwards [Filter.eventually_ge_atTop O] with O' h_le
  exact h_le (hO x (subset_adjoin _ _ (by simp)) hx)

end New
