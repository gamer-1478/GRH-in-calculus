import New.Reduction.IntegralTargetForms
import New.Reduction.PrimeSums
import New.Spanning.SecondMoment.SpanningTheorem
import New.UpperBound.Divisibility.LocalDivisibility
import New.UpperBound.Seesaw.SeesawIdentity
import New.UpperBound.Size.ArchimedeanSize

/-!
# Theorem A (short forms) and Theorem B (enough forms)

The source is the space `ramifiedSourceForms` of ramified source forms. It lies in the space
`SourceForm` of all source forms, whose dimension is written `D_X`. The target is the space
`targetForms`, whose dimension `D.targetDim` is written `d_T`. We define the translates `s 𝔭` of the
map `𝔭` from the source to the target and prove Theorems A and B: the source is spanned by integral
forms `φ` whose images `s 𝔭 φ` have short lifts `Θ₁ s 𝔭 φ`, these images have small index, and the
images of few translates span almost all of the target.

Model (rewrite). Forms are coordinate vectors in `ℂ^n` (`Module.finBasis`); each translate `s 𝔭` is an
explicit `d_T × dim src` complex matrix (`normalizedPoincareMat`), the span of few translates has
dimension equal to the rank of the horizontally stacked matrix, "short" is a bound on the
conjugate squared lengths `uᴴ G u` (a positive rational scalar `c` scales it by `c²`:
`coordNormSqAt_ratCast_smul`), and the gain factor `c_B = ∏ l^{-g_l}` is read off by valuations:
`padicValRat l c_B = -g_l`, `log c_B = ∑ -g_l log l` (product formula for the rational `c_B`),
`‖c_B‖_l = l^{g_l}`. Theorem A (a) is a norm estimate for coordinate vectors, A (b) a statement about
row operations on a family with the determinant divisibility, and B a count of dimensions of column
spaces.

Notions from other files:
* `D.poincare` is the Poincaré map `𝒫` from source forms to the forms on `Y₀`, without the factor
  `poincareScale`, which the number `c_ss` (`D.seesawConst`, entering as its inverse in
  `D.scaledInclusion`) absorbs. `D.chosenGL` is the finite group `Ḡ` acting on the forms on `Y₀`,
  with the central projection `e₀` to the good part.
* `D.Θ ϑ` is the chain of lifts `Θ_ϑ` of target forms for the twist `ϑ`.
* `D.targetLattice` records which target forms are integral at each `ι`, and its `IndexLe y δ` says
  that at every `ι ∣ l` the family `y` becomes integral with loss `δ_l`, where `∑ δ_l log l ≤ δ`.
* `D.gain l` is the divisibility asked of the chain at `l`; `D.errorUnit` is `f a log³ b`, with
  `D.logB` standing for `log b`.
-/

noncomputable section

namespace New

/-- **Scaling of short vectors.** A positive rational `c` is fixed by every `σ ∈ Aut ℂ`, so it
scales the conjugate squared length `(σ v)ᴴ G (σ v)` by `c²`. -/
lemma coordNormSqAt_ratCast_smul {Coord : Type} [Fintype Coord] [DecidableEq Coord]
    (G : Matrix Coord Coord ℚ) (σ : ℂ ≃+* ℂ) (c : ℚ) (v : Coord → ℂ) :
    coordNormSqAt G σ (fun i ↦ (c : ℂ) * v i) = (c : ℝ) ^ 2 * coordNormSqAt G σ v := by
  unfold coordNormSqAt coordInner
  have h : (∑ i, ∑ j, star ((σ ∘ fun i ↦ (c : ℂ) * v i) i) * (G.map (Rat.cast : ℚ → ℂ)) i j *
        (σ ∘ fun i ↦ (c : ℂ) * v i) j) =
      (((c : ℝ) ^ 2 : ℝ) : ℂ) * ∑ i, ∑ j, star ((σ ∘ v) i) * (G.map (Rat.cast : ℚ → ℂ)) i j *
        (σ ∘ v) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Function.comp_apply, map_mul, map_ratCast, star_mul', Complex.star_def,
      Complex.conj_ratCast]
    push_cast; ring
  rw [h, Complex.re_ofReal_mul]

/-- The column space of a linear map is spanned by the images of basis vectors. -/
lemma range_eq_span_basis_images {K U V I : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    (b : Module.Basis I K U) (g : U →ₗ[K] V) :
    g.range = Submodule.span K (Set.range fun i ↦ g (b i)) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The span of the images of finitely many maps is the column space of the block row of their
matrices, so its dimension is the rank of that matrix. -/
lemma finrank_iSup_range_eq_rank_blockRow {K U V I J S : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [Fintype I] [Fintype J] [Fintype S] [DecidableEq I] [DecidableEq J] [DecidableEq S]
    (bU : Module.Basis I K U) (bV : Module.Basis J K V) (f : S → U →ₗ[K] V) :
    Module.finrank K ↥(⨆ s, (f s).range) =
      (Matrix.of fun (i : J) (j : S × I) ↦ LinearMap.toMatrix bU bV (f j.1) i j.2).rank := by
  set A : Matrix J (S × I) K :=
    Matrix.of fun i j ↦ LinearMap.toMatrix bU bV (f j.1) i j.2 with hA
  set F : (S × I → K) →ₗ[K] V := Matrix.toLin (Pi.basisFun K (S × I)) bV A with hF
  have hcol (j : S × I) : F (Pi.basisFun K (S × I) j) = f j.1 (bU j.2) := by
    rw [hF, Matrix.toLin_self]
    simp only [hA, Matrix.of_apply, LinearMap.toMatrix_apply]
    exact bV.sum_repr _
  have hrange : F.range = ⨆ s, (f s).range := by
    rw [range_eq_span_basis_images (Pi.basisFun K (S × I)) F]
    simp only [hcol, range_eq_span_basis_images bU]
    refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun s ↦ Submodule.span_le.2 ?_)
    · rintro _ ⟨⟨s, i⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem s (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(s, i), rfl⟩
  rw [Matrix.rank_eq_finrank_range_toLin A bV (Pi.basisFun K (S × I)), ← hF, hrange]

end New

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

/-! ### The errors in the divisibility of the composite lift -/

/-- A choice of the numbers `err_l` in the theorem on the divisibility of the composite lift. -/
def divisibilityError : ℕ → ℝ := D.exists_err_gaugeLe_compositeLift.choose

/-- The three numerical properties of `err`, and the local statement. -/
lemma divisibilityError_spec :
    (∀ l : ℕ, 0 ≤ D.divisibilityError l) ∧
    (∀ l : ℕ, l ≠ D.N → chiK P.d l = 1 ∨ D.x₁ ≤ l → D.divisibilityError l = 0) ∧
    ∀ U : Finset ℕ, ∑ l ∈ U, D.divisibilityError l * log l ≤ D.errorUnit := by
  have h := D.exists_err_gaugeLe_compositeLift.choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

lemma divisibilityError_nonneg (l : ℕ) : 0 ≤ D.divisibilityError l := D.divisibilityError_spec.1 l

lemma divisibilityError_eq_zero {l : ℕ} (hN : l ≠ D.N) (hl : chiK P.d l = 1 ∨ D.x₁ ≤ l) :
    D.divisibilityError l = 0 :=
  D.divisibilityError_spec.2.1 l hN hl

lemma sum_divisibilityError_mul_log_le (U : Finset ℕ) :
    ∑ l ∈ U, D.divisibilityError l * log l ≤ D.errorUnit :=
  D.divisibilityError_spec.2.2 U

/-- At `l` there is an `𝒪`-module `S` of source forms of colength dividing `l ^ j`,
`j ≤ err_l · D_X`, on which the composite lift has valuation at least `gain_l - err_l`. -/
lemma exists_colengthDvd_gaugeLe_divisibilityError (l : ℕ) [Fact l.Prime] [PadicPlace l] :
    ∃ (j : ℕ) (S : Submodule embValRing D.SourceForm),
      j ≤ D.divisibilityError l * finrank ℂ D.SourceForm ∧
      ColengthDvd (D.integralSourceForms ⊓ D.ramifiedSourceForms.restrictScalars embValRing) S
        (l ^ j) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → l.Coprime ϑ.normQ →
        ∀ φ ∈ S, GaugeLe 1 (l ^ (D.divisibilityError l - D.gain l)) (compositeLift ϑ Ψ φ) := by
  obtain ⟨j, S, h⟩ := D.exists_err_gaugeLe_compositeLift.choose_spec.2.2.2 l
  exact ⟨j, S, h.1, h.2.2.1, h.2.2.2⟩

/-! ### The gain factor as an exponent vector -/

/-- The integer `g_l = ⌊gain_l - err_l⌋`. -/
def gainExponent (l : ℕ) : ℤ := ⌊D.gain l - D.divisibilityError l⌋

/-- The positive rational number `c_B = ∏ l ^ (-g_l)`. -/
def invGainFactor : ℚ := ∏ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (l : ℚ) ^ (-D.gainExponent l)

lemma prime_of_mem_smallNonsplitPrimes_union {l : ℕ} (hl : l ∈ D.smallNonsplitPrimes ∪ {D.N}) :
    l.Prime := by
  simp only [mem_union, mem_singleton, smallNonsplitPrimes, mem_filter] at hl
  rcases hl with ⟨-, h, -⟩ | rfl
  exacts [h, D.N_prime]

lemma invGainFactor_pos : 0 < D.invGainFactor := by
  refine prod_induction _ (fun q : ℚ ↦ 0 < q) (fun _ _ ↦ mul_pos) one_pos fun l hl ↦ ?_
  exact zpow_pos (Nat.cast_pos.2 (D.prime_of_mem_smallNonsplitPrimes_union hl).pos) _

/-- The level `N` is not among the small primes, which lie below `x₁ ≤ N`. -/
lemma level_notMem_smallNonsplitPrimes : D.N ∉ D.smallNonsplitPrimes := by
  intro h
  have h_lt : D.N < ⌈D.x₁⌉₊ := mem_range.1 (mem_of_mem_filter _ h)
  exact absurd D.x₁_le_N (not_le.2 (Nat.lt_ceil.1 h_lt))

/-- A sum over the index set of `c_B` splits into the small primes and the level. -/
lemma sum_smallNonsplitPrimes_union (F : ℕ → ℝ) :
    ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, F l = ∑ l ∈ D.smallNonsplitPrimes, F l + F D.N := by
  rw [sum_union (disjoint_singleton_right.2 D.level_notMem_smallNonsplitPrimes), sum_singleton]

lemma sum_log_smallNonsplitPrimes_union_le : ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l ≤ D.b := by
  rw [D.sum_smallNonsplitPrimes_union]
  have h_term : ∀ l ∈ D.smallNonsplitPrimes, log l ≤ D.x₁ := fun l hl ↦
    (log_le_self l.cast_nonneg).trans
      (Nat.lt_ceil.1 (mem_range.1 (mem_of_mem_filter l hl))).le
  have h_card : (#D.smallNonsplitPrimes : ℝ) ≤ ⌈D.x₁⌉₊ :=
    Nat.cast_le.2 ((card_filter_le _ _).trans_eq (card_range _))
  have h_sum := sum_le_card_nsmul _ _ _ h_term
  rw [nsmul_eq_mul] at h_sum
  have h_box := h_sum.trans (mul_le_mul_of_nonneg_right h_card D.x₁_pos.le)
  linarith [D.ceil_mul_x₁_add_log_N_le]

/-- The `l`-adic valuation of a product of prime powers is the exponent of `l`. -/
lemma padicValRat_prod_prime_zpow (l : ℕ) [hl : Fact l.Prime] (e : ℕ → ℤ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    padicValRat l (∏ p ∈ S, (p : ℚ) ^ e p) = if l ∈ S then e l else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hpp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (mem_insert_of_mem hq)
    have h0 : (p : ℚ) ^ e p ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 hpp.ne_zero)
    have h1 : ∏ q ∈ S, (q : ℚ) ^ e q ≠ 0 := prod_ne_zero_iff.2 fun q hq ↦
      zpow_ne_zero _ (Nat.cast_ne_zero.2 (hS' q hq).ne_zero)
    rw [prod_insert hp, padicValRat.mul h0 h1, ih hS', padicValRat.zpow]
    rcases eq_or_ne l p with rfl | hlp
    · rw [padicValRat.self hl.out.one_lt]
      simp [hp]
    · have : Fact p.Prime := ⟨hpp⟩
      rw [padicValRat.of_nat, padicValNat_primes hlp]
      simp [mem_insert, hlp]

lemma padicValRat_invGainFactor_of_mem (l : ℕ) [hl : Fact l.Prime]
    (hl_mem : l ∈ D.smallNonsplitPrimes ∪ {D.N}) :
    padicValRat l D.invGainFactor = -D.gainExponent l := by
  rw [invGainFactor, padicValRat_prod_prime_zpow l (fun p ↦ -D.gainExponent p) _
    fun _ ↦ D.prime_of_mem_smallNonsplitPrimes_union, ite_eq_left hl_mem]

lemma padicValRat_invGainFactor_of_notMem (l : ℕ) [hl : Fact l.Prime]
    (hl_mem : l ∉ D.smallNonsplitPrimes ∪ {D.N}) : padicValRat l D.invGainFactor = 0 := by
  rw [invGainFactor, padicValRat_prod_prime_zpow l (fun p ↦ -D.gainExponent p) _
    fun _ ↦ D.prime_of_mem_smallNonsplitPrimes_union, ite_eq_right hl_mem]

/-- Outside the index set of `c_B` the exponent `g_l` vanishes. -/
lemma gainExponent_eq_zero_of_notMem (l : ℕ) (hl : l ∉ D.smallNonsplitPrimes ∪ {D.N}) :
    D.gainExponent l = 0 := by
  rw [notMem_union, notMem_singleton] at hl
  have h : chiK P.d l = 1 ∨ D.x₁ ≤ l := chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes hl.1
  simp [gainExponent, D.gain_eq_zero h, D.divisibilityError_eq_zero hl.2 h]

/-- `v_l(c_B) = -g_l` for every prime `l`. -/
lemma padicValRat_invGainFactor (l : ℕ) [hl : Fact l.Prime] :
    padicValRat l D.invGainFactor = -D.gainExponent l := by
  by_cases hm : l ∈ D.smallNonsplitPrimes ∪ {D.N}
  · exact D.padicValRat_invGainFactor_of_mem l hm
  · rw [D.padicValRat_invGainFactor_of_notMem l hm, D.gainExponent_eq_zero_of_notMem l hm,
      neg_zero]

/-- `c_B` has `l`-adic absolute value `‖l‖^{-g_l}`: every other prime is an `l`-adic unit. -/
lemma norm_invGainFactor (l : ℕ) [hl : Fact l.Prime] :
    ‖(D.invGainFactor : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ (-D.gainExponent l) := by
  have h_unit : ∀ p ∈ D.smallNonsplitPrimes ∪ {D.N}, p ≠ l →
      ‖(p : ℂ_[l])‖ ^ (-D.gainExponent p) = 1 := by
    intro p hp hpl
    have h_cop : l.Coprime p :=
      (Nat.coprime_primes hl.out (D.prime_of_mem_smallNonsplitPrimes_union hp)).2 hpl.symm
    rw [h_cop.norm_natCast_eq_one, one_zpow]
  simp only [invGainFactor, Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast, norm_prod, norm_zpow]
  by_cases hm : l ∈ D.smallNonsplitPrimes ∪ {D.N}
  · exact prod_eq_single l h_unit fun h ↦ absurd hm h
  · rw [D.gainExponent_eq_zero_of_notMem l hm, neg_zero, zpow_zero]
    exact prod_eq_one fun p hp ↦ h_unit p hp fun h ↦ hm (h ▸ hp)

/-- **Product formula.** `log c_B = ∑_l (-g_l) log l`. -/
lemma log_invGainFactor_eq_sum :
    log D.invGainFactor = ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, -D.gainExponent l * log l := by
  have h_ne : ∀ l ∈ D.smallNonsplitPrimes ∪ {D.N}, ((l : ℝ) ^ (-D.gainExponent l)) ≠ 0 :=
    fun l hl ↦ zpow_ne_zero _
      (Nat.cast_ne_zero.2 (D.prime_of_mem_smallNonsplitPrimes_union hl).ne_zero)
  have h_cast : (D.invGainFactor : ℝ) =
      ∏ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (l : ℝ) ^ (-D.gainExponent l) := by
    simp only [invGainFactor, Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast]
  rw [h_cast, Real.log_prod h_ne]
  exact sum_congr rfl fun l _ ↦ by rw [Real.log_zpow, Int.cast_neg]

/-- `log c_B ≤ -∑ gain_l log l + f a log³ b + b`, from `-g_l ≤ err_l + 1 - gain_l`. -/
lemma log_invGainFactor_le :
    log D.invGainFactor ≤ -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit + D.b := by
  have h_each : ∀ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (-D.gainExponent l : ℝ) * log l ≤
      D.divisibilityError l * log l + log l - D.gain l * log l := by
    intro l _
    have h_floor : D.gain l - D.divisibilityError l - 1 < (D.gainExponent l : ℝ) :=
      Int.sub_one_lt_floor _
    nlinarith [log_natCast_nonneg l]
  have h := sum_le_sum h_each
  rw [sum_sub_distrib, sum_add_distrib, ← D.log_invGainFactor_eq_sum,
    D.sum_smallNonsplitPrimes_union fun l ↦ D.gain l * log l,
    D.gain_eq_zero (.inr D.x₁_le_N), zero_mul, add_zero] at h
  linarith [D.sum_divisibilityError_mul_log_le (D.smallNonsplitPrimes ∪ {D.N}),
    D.sum_log_smallNonsplitPrimes_union_le]

/-! ### The map from source forms to target forms -/

/-- A non-zero constant `c_ss` for which the seesaw identity holds. -/
def seesawConst : ℂˣ := (D.seesaw_identity D.besselForm D.besselPoint).choose

/-- The inclusion of the ramified source forms, times `c_ss⁻¹`. -/
def scaledInclusion : D.ramifiedSourceForms →ₗ[ℂ] D.SourceForm :=
  (D.seesawConst⁻¹ : ℂˣ).val • D.ramifiedSourceForms.subtype

/-- The map `φ ↦ #Ḡ · e₀ s c_ss⁻¹ 𝒫 φ`. -/
abbrev projectedPoincare (s : D.chosenGL) : D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  D.goodPoincare s ∘ₗ D.scaledInclusion

/-- The translate `s 𝔭` of `𝔭 = c_B c_ss⁻¹ #Ḡ · e₀ 𝒫`. -/
def normalizedPoincare (s : D.chosenGL) : D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  (D.invGainFactor : ℂ) • D.projectedPoincare s

/-- `s 𝔭` is the translate by `s` of `𝔭`: the central idempotent `e₀` commutes with `s`. -/
lemma coe_normalizedPoincare (s : D.chosenGL) (φ : D.ramifiedSourceForms) :
    (D.normalizedPoincare s φ : D.principalForms (D.spaceY 0)) =
      D.principalRep (D.spaceY 0) s (D.normalizedPoincare 1 φ) := by
  set ρ := D.principalRep (D.spaceY 0) with hρ
  have h_alg : Commute (MonoidAlgebra.of ℂ D.chosenGL s) D.e₀ :=
    (D.isCentralProj_e₀.2.commute (.of ℂ D.chosenGL s))
  have h_op : ρ s * ρ.asAlgebraHom D.e₀ = ρ.asAlgebraHom D.e₀ * ρ s := by
    have h := congrArg ρ.asAlgebraHom h_alg.eq
    simpa only [map_mul, Representation.asAlgebraHom_of] using h
  have h_coe (t : D.chosenGL) : (D.normalizedPoincare t φ : D.principalForms (D.spaceY 0)) =
      (D.invGainFactor : ℂ) • (Nat.card D.chosenGL : ℂ) •
        ρ.asAlgebraHom D.e₀ (ρ t (D.poincare (D.scaledInclusion φ))) := rfl
  rw [h_coe s, h_coe 1, map_one, map_smul, map_smul]
  exact congrArg _ (congrArg _ (LinearMap.congr_fun h_op _).symm)

/-- The ramified source forms that are integral at every `ι`. -/
def integralRamified : Set D.ramifiedSourceForms :=
  {φ : D.ramifiedSourceForms |
    ∀ ι : PrimePadicIso, letI := ι.place; (φ : D.SourceForm) ∈ D.integralSourceForms}

/-- The seesaw identity for `z = c_ss⁻¹ 𝒫 φ`: the constants cancel. -/
lemma exists_lowerChain_poincare_eq (ϑ : D.Twist) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ := by
  obtain ⟨Ψ, hΨ, h⟩ := (D.seesaw_identity D.besselForm D.besselPoint).choose_spec ϑ
  refine ⟨Ψ, hΨ, fun φ ↦ ?_⟩
  have h_scale : D.scaledInclusion φ =
      ((D.seesawConst⁻¹ : ℂˣ) : ℂ) • (φ : D.SourceForm) := rfl
  have h' : D.lowerChain ϑ.toTameChar (D.poincare (φ : D.SourceForm)) =
      (D.seesawConst : ℂ) • compositeLift ϑ.toTameChar Ψ φ := h φ
  rw [h_scale, map_smul, map_smul, h', smul_smul, Units.inv_mul, one_smul]

/-- In coordinates `Θ₁ s 𝔭 φ` is `c_B` times the vector of `Θ₁` of the unscaled map, so its squared
length is multiplied by `c_B² = exp (2 log c_B)`. -/
lemma normSqAt_normalizedPoincare (s : D.chosenGL) (φ : D.ramifiedSourceForms) (σ : ℂ ≃+* ℂ) :
    (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ =
      exp (2 * log D.invGainFactor) * (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ := by
  have h_vec : D.targetLattice.lift 1 (D.normalizedPoincare s φ) =
      fun i ↦ (D.invGainFactor : ℂ) * D.targetLattice.lift 1 (D.projectedPoincare s φ) i := by
    have h : D.normalizedPoincare s φ = (D.invGainFactor : ℂ) • D.projectedPoincare s φ := rfl
    rw [h, map_smul]
    rfl
  have h_sq : exp (2 * log D.invGainFactor) = (D.invGainFactor : ℝ) ^ 2 := by
    rw [two_mul, exp_add, exp_log (Rat.cast_pos.2 D.invGainFactor_pos), sq]
  rw [← normSqAt_targetLattice, ← normSqAt_targetLattice, D.normSqAt_eq_coordNormSqAt,
    D.normSqAt_eq_coordNormSqAt, h_vec, coordNormSqAt_ratCast_smul, h_sq]

/-! ### Matrix model of the translates -/

/-- The matrix of `s 𝔭` in the coordinate bases of the forms. -/
def normalizedPoincareMat (s : D.chosenGL) :
    Matrix (Fin (finrank ℂ D.targetForms)) (Fin (finrank ℂ D.ramifiedSourceForms)) ℂ :=
  LinearMap.toMatrix (Module.finBasis ℂ D.ramifiedSourceForms) (Module.finBasis ℂ D.targetForms)
    (D.normalizedPoincare s)

/-- The dimension of the range of `s 𝔭` is the rank of its matrix. -/
lemma finrank_range_normalizedPoincare_eq_rank (s : D.chosenGL) :
    finrank ℂ (D.normalizedPoincare s).range = (D.normalizedPoincareMat s).rank := by
  rw [normalizedPoincareMat, Matrix.rank_eq_finrank_range_toLin _ (Module.finBasis ℂ D.targetForms)
    (Module.finBasis ℂ D.ramifiedSourceForms), Matrix.toLin_toMatrix]

/-- The dimension of the span of the translates `s ∈ t` is the rank of the stacked matrix. -/
lemma finrank_iSup_range_normalizedPoincare_eq_rank (t : Finset D.chosenGL) :
    finrank ℂ ↥(⨆ s ∈ t, (D.normalizedPoincare s).range) =
      (Matrix.of fun (i : Fin (finrank ℂ D.targetForms))
        (j : t × Fin (finrank ℂ D.ramifiedSourceForms)) ↦
          D.normalizedPoincareMat j.1 i j.2).rank := by
  classical
  rw [iSup_subtype']
  exact finrank_iSup_range_eq_rank_blockRow (Module.finBasis ℂ D.ramifiedSourceForms)
    (Module.finBasis ℂ D.targetForms) fun s : t ↦ D.normalizedPoincare s

/-! ### Theorem A (a): lengths of vectors -/

/-- **Exponent bookkeeping.** The gains in `2 log c_B` cancel those of the chain, and
`x⁹⁹ + 4 errorUnit + 2b ≤ f a log⁴ b`. -/
lemma exponent_bookkeeping :
    2 * log D.invGainFactor + (D.x ^ 99 + (D.errorUnit + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit))) ≤
      D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4 := by
  have herr : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b ≤ D.f * D.a * D.logB ^ 4 :=
    D.error_terms_le
  linarith [D.log_invGainFactor_le]

/-- The vector bound for `s 𝔭 φ` when the values of `φ` have conjugate squared length at most
`exp errorUnit`. -/
lemma normSqAt_normalizedPoincare_le (s : D.chosenGL) (φ : D.ramifiedSourceForms)
    (σ : ℂ ≃+* ℂ)
    (hφ : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.SourceForm).val g) ≤ exp D.errorUnit) :
    (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ ≤
      exp (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4) := by
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ,
      IsChainDatum (1 : D.MFoldTwist).toTwist Ψ ∧ ∀ φ : D.ramifiedSourceForms,
        D.lowerChain .one (D.poincare (D.scaledInclusion φ)) = compositeLift .one Ψ φ :=
    D.exists_lowerChain_poincare_eq 1
  have h_chain (g : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (D.lowerChain .one (D.poincare (D.scaledInclusion φ))).val g) ≤
        exp (D.errorUnit + (D.mainAmount - D.m * D.totalRemainder +
          2 * ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit)) := by
    rw [h_seesaw φ]
    exact weylNormSq_compositeLift_le hΨ hφ g
  have h_proj : (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤
      exp (D.x ^ 99 + (D.errorUnit + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit))) :=
    normSqAt_goodProjTranslate_le h_chain
  rw [D.normSqAt_normalizedPoincare]
  refine (mul_le_mul_of_nonneg_left h_proj (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  exact D.exponent_bookkeeping

/-- **Theorem A (a).** The source is spanned by integral forms whose images `Θ₁ s 𝔭 φ` are short. -/
theorem span_short_integralRamified_eq_top :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4)} = ⊤ := by
  rw [eq_top_iff, ← D.span_isShort_ramifiedSourceForms_eq_top, span_le]
  intro φ hφ
  refine subset_span ⟨fun ι ↦ ?_, fun s σ ↦ D.normSqAt_normalizedPoincare_le s φ σ (hφ.2 σ)⟩
  let : PadicPlace ι.1 := ι.place
  exact ⟨φ.val.prop, hφ.1 ι.1⟩

lemma finrank_sourceForm_le_two_mul :
    finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
  have h_half : (D.f : ℝ) / (D.N - 1) ≤ 2⁻¹ :=
    D.f_div_N_sub_one_le.trans D.inv_b_pow_eight_le_half
  have h := D.le_finrank_ramifiedSourceForms
  have hX : (0 : ℝ) ≤ finrank ℂ D.SourceForm := Nat.cast_nonneg _
  have : (finrank ℂ D.SourceForm : ℝ) ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
    nlinarith [mul_le_mul_of_nonneg_right h_half hX]
  exact_mod_cast this

/-! ### Theorem A (b): row operations and determinants -/

/-- If `B_ϑ φ` has valuation at least `gain_l - err_l` then `c_B B_ϑ φ` is integral at `l`. -/
lemma gaugeLe_invGainFactor_smul (l : ℕ) [Fact l.Prime] [PadicPlace l] (ϑ : D.Twist)
    (Ψ : D.Translations →₀ ℂ) (φ : D.SourceForm)
    (h : GaugeLe 1 ((l : ℝ) ^ (D.divisibilityError l - D.gain l))
      (compositeLift ϑ.toTameChar Ψ φ)) :
    GaugeLe 1 1 ((D.invGainFactor : ℂ) • compositeLift ϑ.toTameChar Ψ φ) := by
  intro g
  have h_int := h.zpow_neg_smul
    ((Int.floor_le _).trans_eq (neg_sub _ _).symm) g
  have h_norm : ‖ιₚ (D.invGainFactor : ℂ)‖ = ‖ιₚ ((l : ℂ) ^ (-D.gainExponent l))‖ := by
    rw [map_ratCast, map_zpow₀, map_natCast, norm_zpow]
    exact D.norm_invGainFactor l
  change weylGauge _ _ _ ((D.invGainFactor : ℂ) •
    (compositeLift ϑ.toTameChar Ψ φ).val _) ≤ 1
  rw [weylGauge_smul, h_norm, ← weylGauge_smul]
  exact h_int

/-- Integrality of the chain at `ι` for all twists prime to `l` makes `s 𝔭 φ` integral at `ι`. -/
lemma normalizedPoincare_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.ramifiedSourceForms}
    (hφ : ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.1 ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.1 : ℕ) : ℝ) ^ (D.divisibilityError ι.1 - D.gain ι.1)) (compositeLift ϑ Ψ φ)) :
    D.normalizedPoincare s φ ∈ D.targetLattice.integralVectors ι := by
  let : PadicPlace ι.1 := ι.place
  rw [mem_integralVectors_targetLattice]
  intro ϑ hϑ
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ.toTwist Ψ ∧
      ∀ φ : D.ramifiedSourceForms, D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ :=
    D.exists_lowerChain_poincare_eq ϑ
  have h_B := D.gaugeLe_invGainFactor_smul ι.1 ϑ.toTwist Ψ φ (hφ ϑ Ψ hΨ hϑ)
  have h_z : (D.invGainFactor : ℂ) • D.lowerChainAtLevel ϑ (D.poincare (D.scaledInclusion φ)) ∈
      integralForms ι.place := fun g ↦ by
    change weylGauge D.columnsY (D.lastEntry D.m) g ((D.invGainFactor : ℂ) •
      (D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ))).val g) ≤ 1
    rw [h_seesaw φ]
    simpa using h_B g
  have h_smul : D.Θ ϑ (D.normalizedPoincare s φ) =
      (D.invGainFactor : ℂ) • D.Θ ϑ (D.projectedPoincare s φ) :=
    (D.Θ ϑ).map_smul _ _
  rw [h_smul]
  exact goodProjTranslate_mem_integralForms ι.place h_z s

lemma indexLe_of_mem_image_normalizedPoincare (s : D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)) := by
  refine TwistedLattice.indexLe_of_colengthDvd
    (e := fun l ↦ finrank ℂ D.SourceForm * D.divisibilityError l)
    (fun l ↦ mul_nonneg (Nat.cast_nonneg _) (D.divisibilityError_nonneg l)) (fun U _ ↦ ?_)
    fun ι ↦ ?_
  · have h_dim : (finrank ℂ D.SourceForm : ℝ) ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
      exact_mod_cast D.finrank_sourceForm_le_two_mul
    have h_sum : ∑ l ∈ U, (finrank ℂ D.SourceForm : ℝ) * D.divisibilityError l * log l =
        finrank ℂ D.SourceForm * ∑ l ∈ U, D.divisibilityError l * log l := by
      rw [mul_sum]
      exact sum_congr rfl fun l _ ↦ mul_assoc _ _ _
    rw [h_sum]
    refine (mul_le_mul_of_nonneg_left (D.sum_divisibilityError_mul_log_le U)
      (Nat.cast_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_right h_dim D.errorUnit_pos.le).trans_eq (by ring)
  let : PadicPlace ι.1 := ι.place
  obtain ⟨j, S, hj, h_col, h_gauge⟩ := D.exists_colengthDvd_gaugeLe_divisibilityError ι.1
  let A : D.ramifiedSourceForms →ₗ[ι.integers] D.targetForms :=
    (D.normalizedPoincare s).restrictScalars _
  let M : Submodule ι.integers D.ramifiedSourceForms :=
    D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars _)
  refine ⟨j, M.map A, hj.trans_eq (mul_comm _ _), fun i ↦ ?_, fun k Φ hΦ ↦ ?_⟩
  · obtain ⟨φ, hφ, h⟩ := hy i
    exact ⟨φ, hφ ι, h⟩
  -- row operations: lift the family to the source and use the determinant there
  simp only [Submodule.mem_map] at hΦ
  choose ψ hψ hAψ using hΦ
  obtain ⟨m, h_det, h_mem⟩ := h_col k (fun i ↦ (ψ i : D.SourceForm))
    fun i ↦ ⟨hψ i, (ψ i).prop⟩
  refine ⟨m, h_det, fun i ↦ ?_⟩
  have h_row : ∑ c, m i c • Φ c = A (∑ c, m i c • ψ c) := by
    rw [map_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [← hAψ c]
    exact (A.map_smul _ _).symm
  have h_S : ((∑ c, m i c • ψ c : D.ramifiedSourceForms) : D.SourceForm) ∈ S := by
    have h := h_mem i
    rw [AddSubmonoidClass.coe_finsetSum]
    exact h
  rw [h_row]
  exact D.normalizedPoincare_mem_integralVectors s fun ϑ Ψ hΨ hϑ ↦ h_gauge ϑ Ψ hΨ hϑ _ h_S

/-- **Theorem A (b).** A family of images of translates `s ∈ t` has logarithmic index at most
`#t · dim src · 2 f a log³ b`. -/
theorem indexLe_normalizedPoincare (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)) := by
  rw [mul_assoc]
  exact TwistedLattice.indexLe_card_mul (A := fun s ↦ D.normalizedPoincare s '' D.integralRamified)
    t (fun s _ _ _ hz ↦ D.indexLe_of_mem_image_normalizedPoincare s hz) hy

/-! ### Theorem B: dimensions of column spaces -/

/-- The column space of `s 𝔭` is the image of the ramified forms: rescale preimages by `c_B / c_ss`,
which is not zero. -/
lemma range_normalizedPoincare (s : D.chosenGL) :
    (D.normalizedPoincare s).range = D.ramifiedSourceForms.map (D.goodPoincare s) := by
  set c : ℂ := (D.invGainFactor : ℂ) * ((D.seesawConst⁻¹ : ℂˣ) : ℂ) with hc
  have hc0 : c ≠ 0 :=
    mul_ne_zero (Rat.cast_ne_zero.2 D.invGainFactor_pos.ne') (Units.ne_zero _)
  have h_apply (φ : D.ramifiedSourceForms) :
      D.normalizedPoincare s φ = D.goodPoincare s (c • (φ : D.SourceForm)) := by
    rw [hc, mul_smul, map_smul]
    rfl
  ext y
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨c • (φ : D.SourceForm), D.ramifiedSourceForms.smul_mem c φ.prop, (h_apply φ).symm⟩
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨c⁻¹ • ⟨φ, hφ⟩, ?_⟩
    rw [h_apply, Submodule.coe_smul, smul_inv_smul₀ hc0]

lemma five_halves_mul_one_add_log_le :
    5 / 2 * (1 + log (16 * (8 * D.b ^ 2)⁻¹)⁻¹) ≤ 5 * log (1 + 2 * D.b ^ 2) := by
  have hb := D.three_lt_b
  have h_arg : (16 * (8 * D.b ^ 2)⁻¹)⁻¹ = D.b ^ 2 / 2 := by
    have := D.b_pos.ne'
    field_simp
    ring
  have h_le : log (D.b ^ 2 / 2) ≤ log (1 + 2 * D.b ^ 2) :=
    log_le_log (by have := D.b_pos; positivity) (by nlinarith)
  have h_one : 1 ≤ log (1 + 2 * D.b ^ 2) := by
    rw [le_log_iff_exp_le (by positivity)]
    nlinarith [exp_one_lt_three]
  rw [h_arg]
  linarith

lemma targetDim_pos : 0 < D.targetDim := Nat.pos_of_ne_zero D.finrank_targetForms_ne_zero

lemma inv_eight_mul_b_sq_lt : (8 * D.b ^ 2)⁻¹ < 1 / 16 := by
  rw [one_div]
  refine inv_strictAnti₀ (by norm_num) ?_
  nlinarith [D.three_lt_b]

lemma inv_b_pow_eight_mul_log_le :
    (D.b ^ 8)⁻¹ * (5 * log (1 + 2 * D.b ^ 2)) ≤ 2 / D.b ^ 2 := by
  have hb := D.three_lt_b
  have hb0 := D.b_pos
  have hlog : log (1 + 2 * D.b ^ 2) ≤ 2 * D.b ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 * D.b ^ 2)
    linarith
  have hb2 : 9 < D.b ^ 2 := by nlinarith
  have h4 : 5 ≤ D.b ^ 4 := by nlinarith [hb2, sq_nonneg (D.b ^ 2 - 9)]
  have h48 := mul_le_mul_of_nonneg_left h4 (pow_pos hb0 4).le
  rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 5 * log (1 + 2 * D.b ^ 2) * D.b ^ 2 ≤ 5 * (2 * D.b ^ 2) * D.b ^ 2 := by gcongr
    _ = 10 * D.b ^ 4 := by ring
    _ ≤ 2 * D.b ^ 8 := by nlinarith [h48]

/-- Few translates of the image of all source forms span all but `2 d_T / b²` dimensions (the
second-moment input `isSpread_goodPoincare`, with `ε = (8b²)⁻¹`). -/
lemma exists_few_translates_all_sources :
    ∃ t : Finset D.chosenGL,
      (#t : ℝ) * finrank ℂ D.SourceForm ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 2 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.goodPoincare s).range) := by
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  have hε : (0 : ℝ) < (8 * D.b ^ 2)⁻¹ := by have := D.b_pos; positivity
  obtain ⟨t, h_count, h_span⟩ :=
    D.isSpread_goodPoincare.exists_few_le_finrank_iSup_range D.targetDim_pos hε
      D.inv_eight_mul_b_sq_lt
  have h_eps : 16 * (8 * D.b ^ 2)⁻¹ = 2 / D.b ^ 2 := by
    have := D.b_pos.ne'
    field_simp
    ring
  refine ⟨t, h_count.trans ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right D.five_halves_mul_one_add_log_le
      (Nat.cast_nonneg (α := ℝ) D.targetDim)
    exact h.trans_eq (by ring)
  · rw [← h_eps]
    exact h_span

/-- There is a set `t` of translates with `#t · dim src ≤ 5 d_T log (1 + 2 b²)` whose images span
at least `(1 - 4 / b²) d_T` dimensions. -/
theorem exists_le_finrank_iSup_range_normalizedPoincare :
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.normalizedPoincare s).range) := by
  obtain ⟨t, h_few, h_span⟩ := D.exists_few_translates_all_sources
  have h_sub : (finrank ℂ D.ramifiedSourceForms : ℝ) ≤ finrank ℂ D.SourceForm :=
    Nat.cast_le.2 D.ramifiedSourceForms.finrank_le
  have hn : (0 : ℝ) ≤ #t := Nat.cast_nonneg _
  have hX : (0 : ℝ) ≤ finrank ℂ D.SourceForm := Nat.cast_nonneg _
  have hT : (0 : ℝ) ≤ D.targetDim := Nat.cast_nonneg _
  refine ⟨t, (mul_le_mul_of_nonneg_left h_sub hn).trans h_few, ?_⟩
  -- each translate loses at most the codimension of the ramified forms
  have h_codim : (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      (D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm := by
    have h1 := D.le_finrank_ramifiedSourceForms
    have h2 := mul_le_mul_of_nonneg_right D.f_div_N_sub_one_le hX
    linarith
  have h_loss : (#t : ℝ) * (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms) ≤
      2 / D.b ^ 2 * D.targetDim := by
    have hb8 : (0 : ℝ) ≤ (D.b ^ 8)⁻¹ := by have := D.b_pos; positivity
    have h1 := mul_le_mul_of_nonneg_left h_codim hn
    have h2 := mul_le_mul_of_nonneg_left h_few hb8
    have h3 := mul_le_mul_of_nonneg_right D.inv_b_pow_eight_mul_log_le hT
    nlinarith
  have h_rank := finrank_biSup_range_le D.goodPoincare t D.ramifiedSourceForms
  have h_four : 4 / D.b ^ 2 * (D.targetDim : ℝ) =
      2 / D.b ^ 2 * D.targetDim + 2 / D.b ^ 2 * D.targetDim := by ring
  rw [iSup_congr fun s ↦ iSup_congr fun _ ↦ D.range_normalizedPoincare s]
  linarith

/-- **Theorem B.** -/
theorem enough_forms :
    0 < D.targetDim ∧
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.normalizedPoincare s).range) :=
  ⟨D.targetDim_pos, D.exists_le_finrank_iSup_range_normalizedPoincare⟩

/-- **Theorem B in matrix form.** The stacked matrix `[s 𝔭]_{s ∈ t}` has rank at least
`(1 - 4/b²) d_T`. -/
theorem enough_forms_rank :
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤
        (Matrix.of fun (i : Fin (finrank ℂ D.targetForms))
          (j : t × Fin (finrank ℂ D.ramifiedSourceForms)) ↦
            D.normalizedPoincareMat j.1 i j.2).rank := by
  obtain ⟨t, ht, hr⟩ := D.exists_le_finrank_iSup_range_normalizedPoincare
  exact ⟨t, ht, by rw [← D.finrank_iSup_range_normalizedPoincare_eq_rank]; exact hr⟩

end New.Data

end
