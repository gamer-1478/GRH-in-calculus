import Lib.General.Geometry.ProjectiveSpace

/-!
# Étale charts as solved systems with invertible Jacobian; atlases

Model. An affine piece is the solution set in `Aⁿ` of finitely many polynomials. An étale chart picks
`m` of the equations and `m` of the variables with invertible Jacobian determinant; the other `d`
variables are the coordinates. Lifting through a square-zero extension is one Newton step (first
order Taylor formula). An atlas is a finite set of charts whose Jacobian determinants, together with
the equations, generate the unit ideal.
-/

noncomputable section

open MvPolynomial Matrix

namespace New

/-! ## First order Taylor formula and the Newton step -/

variable {k : Type} [CommRing k] {σ μ : Type} {A B : Type*} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

/-- Taylor's formula is exact at first order when all products of increments vanish. -/
lemma aeval_add_of_sq_zero [Fintype σ] (p : MvPolynomial σ k) (v ε : σ → A)
    (h : ∀ i j, ε i * ε j = 0) :
    aeval (v + ε) p = aeval v p + ∑ i, aeval v (pderiv i p) * ε i := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    have h0 : (∑ i, aeval v (pderiv i p) * ε i) * ε j = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_assoc, h, mul_zero]
    have hX : ∑ i, aeval v (pderiv i (X j : MvPolynomial σ k)) * ε i = ε j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        rw [pderiv_X_of_ne hi.symm, map_zero, zero_mul]
      · simp
    have hs : ∑ i, aeval v (pderiv i (p * X j)) * ε i =
        (∑ i, aeval v (pderiv i p) * ε i) * v j + aeval v p * ε j := by
      conv_rhs => rw [← hX]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [pderiv_mul, map_add, map_mul, aeval_X]
      ring
    rw [hs, map_mul, map_mul, aeval_X, aeval_X, hp, Pi.add_apply]
    linear_combination h0

/-- A surjection with square-zero kernel reflects units: `(1 + n)(1 - n) = 1`. -/
lemma isUnit_of_isUnit_map_of_sq_zero (φ : A →+* B) (hφ : Function.Surjective φ)
    (hsq : ∀ x y, φ x = 0 → φ y = 0 → x * y = 0) {x : A} (h : IsUnit (φ x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨y, hy⟩ := hφ (u⁻¹ : Bˣ)
  have hn : φ (x * y - 1) = 0 := by rw [map_sub, map_mul, map_one, ← hu, hy]; simp
  have h1 : (x * y) * (1 - (x * y - 1)) = 1 := by linear_combination -(hsq _ _ hn hn)
  exact isUnit_of_mul_isUnit_left (IsUnit.of_mul_eq_one _ h1)

/-- **Newton step.** `c` marks the unknown variables, `f` the equations, `w` any lift. If `w` solves
the equations modulo a square-zero ideal and the Jacobian in the unknowns is invertible there, there
is exactly one solution with the same reduction and the same remaining coordinates. -/
theorem newton_lift [Fintype σ] [Fintype μ] [DecidableEq μ] {c : μ → σ}
    (hc : Function.Injective c) (f : μ → MvPolynomial σ k) (φ : A →ₐ[k] B)
    (hφ : Function.Surjective φ) (hsq : ∀ x y, φ x = 0 → φ y = 0 → x * y = 0) (w : σ → A)
    (hsol : ∀ r, aeval (fun i ↦ φ (w i)) (f r) = 0)
    (hdet : IsUnit (Matrix.of fun r s ↦ aeval (fun i ↦ φ (w i)) (pderiv (c s) (f r))).det) :
    ∃! v : σ → A, (∀ r, aeval v (f r) = 0) ∧ (∀ i, φ (v i) = φ (w i)) ∧
      ∀ i, i ∉ Set.range c → v i = w i := by
  have hev (p : MvPolynomial σ k) : aeval (fun i ↦ φ (w i)) p = φ (aeval w p) :=
    (DFunLike.congr_fun (comp_aeval w φ) p).symm
  set J : Matrix μ μ A := Matrix.of fun r s ↦ aeval w (pderiv (c s) (f r)) with hJ
  set F : μ → A := fun r ↦ aeval w (f r) with hF
  have hJdet : IsUnit J.det := by
    refine isUnit_of_isUnit_map_of_sq_zero φ.toRingHom hφ hsq ?_
    rw [RingHom.map_det]
    have : φ.toRingHom.mapMatrix J =
        Matrix.of fun r s ↦ aeval (fun i ↦ φ (w i)) (pderiv (c s) (f r)) := by
      ext r s
      simp [hJ, hev]
    rwa [this]
  have hF0 (r : μ) : φ (F r) = 0 := by rw [hF, ← hev]; exact hsol r
  set δ : μ → A := -(J⁻¹ *ᵥ F) with hδ
  have hJδ : J *ᵥ δ = -F := by
    rw [hδ, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hJdet, one_mulVec]
  have hδ0 (s : μ) : φ (δ s) = 0 := by
    simp [hδ, mulVec, dotProduct, map_sum, hF0]
  -- Taylor at `w` for increments supported on the unknowns
  have key (δ' : μ → A) (h0 : ∀ s, φ (δ' s) = 0) (r : μ) :
      aeval (w + Function.extend c δ' 0) (f r) = F r + (J *ᵥ δ') r := by
    have hε (i : σ) : φ (Function.extend c δ' 0 i) = 0 := by
      by_cases hi : ∃ s, c s = i
      · obtain ⟨s, rfl⟩ := hi
        rw [hc.extend_apply]; exact h0 s
      · rw [Function.extend_apply' _ _ _ hi]; simp
    rw [aeval_add_of_sq_zero _ _ _ fun i j ↦ hsq _ _ (hε i) (hε j)]
    congr 1
    refine (Fintype.sum_of_injective c hc (fun s ↦ J r s * δ' s) _ (fun i hi ↦ ?_) fun s ↦ ?_).symm
    · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, mul_zero]
    · rw [hc.extend_apply]; rfl
  refine ⟨w + Function.extend c δ 0, ⟨fun r ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
  · rw [key δ hδ0, hJδ, Pi.neg_apply, add_neg_cancel]
  · by_cases hi : ∃ s, c s = i
    · obtain ⟨s, rfl⟩ := hi
      rw [Pi.add_apply, hc.extend_apply, map_add, hδ0, add_zero]
    · rw [Pi.add_apply, Function.extend_apply' _ _ _ hi, Pi.zero_apply, add_zero]
  · rw [Pi.add_apply, Function.extend_apply' _ _ _ hi, Pi.zero_apply, add_zero]
  · rintro v ⟨hv, hφv, hvw⟩
    set δ' : μ → A := fun s ↦ v (c s) - w (c s) with hδ'
    have hv' : v = w + Function.extend c δ' 0 := by
      funext i
      by_cases hi : ∃ s, c s = i
      · obtain ⟨s, rfl⟩ := hi
        rw [Pi.add_apply, hc.extend_apply, hδ']; ring
      · rw [Pi.add_apply, Function.extend_apply' _ _ _ hi, Pi.zero_apply, add_zero]
        exact hvw i hi
    have h0 (s : μ) : φ (δ' s) = 0 := by rw [hδ', map_sub, hφv, sub_self]
    have hJ' : J *ᵥ δ' = -F := by
      funext r
      have := key δ' h0 r
      rw [← hv', hv r] at this
      rw [Pi.neg_apply]
      exact eq_neg_of_add_eq_zero_right this.symm
    have : δ' = δ := by
      have h := congrArg (J⁻¹ *ᵥ ·) hJ'
      simpa [mulVec_mulVec, nonsing_inv_mul _ hJdet, mulVec_neg, hδ] using h
    rw [hv', this]

/-- Modulo `p^k`, `k ≥ 1`, the next level is a square-zero extension: this is Hensel's step. -/
lemma zmod_pow_step_sq_zero (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) (x y : ZMod (p ^ (k + 1)))
    (hx : ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k)) x = 0)
    (hy : ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k)) y = 0) : x * y = 0 := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have key (z : ZMod (p ^ (k + 1)))
      (hz : ZMod.castHom (pow_dvd_pow p k.le_succ) (ZMod (p ^ k)) z = 0) : p ^ k ∣ z.val := by
    rwa [ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.natCast_eq_zero_iff] at hz
  have h : ((x.val * y.val : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    refine dvd_trans (pow_dvd_pow p (show k + 1 ≤ k + k by omega)) ?_
    rw [pow_add]
    exact mul_dvd_mul (key x hx) (key y hy)
  simpa using h

end New

namespace New.Variety

variable {k : Type} [CommRing k] {σ : Type} {d n : ℕ} {A B : Type} [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

/-! ## Affine systems, open and closed loci -/

/-- A finite system of polynomial equations. -/
structure AffSys (k : Type) [CommRing k] (σ : Type) where
  eqns : Finset (MvPolynomial σ k)

def AffSys.IsSol (F : AffSys k σ) (v : σ → A) : Prop := ∀ q ∈ F.eqns, aeval v q = 0

lemma AffSys.IsSol.map {F : AffSys k σ} {v : σ → A} (h : F.IsSol v) (φ : A →ₐ[k] B) :
    F.IsSol fun i ↦ φ (v i) := fun q hq ↦ by
  rw [← DFunLike.congr_fun (comp_aeval v φ) q, AlgHom.comp_apply, h q hq, map_zero]

/-- Affine `d`-space over the ring of values `A`. -/
abbrev affineSpace (A : Type) (d : ℕ) := Fin d → A

/-- The entries generate the unit ideal: the complement of the origin. -/
def unimodular (A : Type) [CommRing A] (d : ℕ) : Set (affineSpace A d) :=
  {v | Ideal.span (Set.range v) = ⊤}

/-- Over a local ring, unimodular means that one entry is a unit. -/
lemma mem_unimodular_iff [IsLocalRing A] (v : affineSpace A d) :
    v ∈ unimodular A d ↔ ∃ i, IsUnit (v i) := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩) hi⟩
  by_contra hc
  have : Ideal.span (Set.range v) ≤ IsLocalRing.maximalIdeal A :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact fun hu ↦ hc ⟨i, hu⟩)
  rw [h] at this
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.1 this)

/-- The open set defined by the functions `S`: their values generate the unit ideal. -/
def openLocus (S : Set (MvPolynomial σ k)) (v : σ → A) : Prop :=
  Ideal.span ((fun h ↦ aeval v h) '' S) = ⊤

lemma openLocus.map {S : Set (MvPolynomial σ k)} {v : σ → A} (h : openLocus S v)
    (φ : A →ₐ[k] B) : openLocus S fun i ↦ φ (v i) := by
  have := congrArg (Ideal.map φ.toRingHom) h
  rw [Ideal.map_top, Ideal.map_span, Set.image_image] at this
  unfold openLocus
  convert this using 2
  exact Set.image_congr fun p _ ↦ (DFunLike.congr_fun (comp_aeval v φ) p).symm

/-- The ideal along which two affine points coincide. -/
def agreeIdeal (x y : σ → A) : Ideal A := Ideal.span (Set.range fun i ↦ x i - y i)

lemma map_eq_iff_agreeIdeal_le_ker (x y : σ → A) (φ : A →+* B) :
    (fun i ↦ φ (x i)) = (fun i ↦ φ (y i)) ↔ agreeIdeal x y ≤ RingHom.ker φ := by
  simp [agreeIdeal, Ideal.span_le, Set.range_subset_iff, funext_iff, sub_eq_zero]

/-- The ideal of `2 × 2` minors: the locus where two projective points coincide. -/
def minorIdeal (x y : σ → A) : Ideal A :=
  Ideal.span (Set.range fun p : σ × σ ↦ x p.1 * y p.2 - x p.2 * y p.1)

/-- Separatedness of projective space: coincidence is the vanishing of the minors. -/
lemma proportional_map_iff_minorIdeal_le_ker [IsLocalRing B] (x y : σ → A) (φ : A →+* B)
    (hx : ∃ i, IsUnit (φ (x i))) (hy : ∃ i, IsUnit (φ (y i))) :
    Proportional (fun i ↦ φ (x i)) (fun i ↦ φ (y i)) ↔ minorIdeal x y ≤ RingHom.ker φ := by
  rw [minorIdeal, Ideal.span_le]
  constructor
  · rintro ⟨u, _, e⟩ _ ⟨⟨a, b⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_mul, congrFun e a, congrFun e b]
    ring
  · intro h
    refine proportional_of_minors hx hy fun a b ↦ ?_
    have := h ⟨(a, b), rfl⟩
    rwa [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero] at this

/-- The points none of whose values in fields equals one of the given `k`-points form the open set
of the product of the ideals `(v - z)`. -/
lemma forall_field_ne_iff_prod_eq_top (s : Finset (σ → k)) (v : σ → A) :
    (∀ (K : Type) [Field K] (φ : A →+* K), ∀ z ∈ s,
        (fun i ↦ φ (v i)) ≠ fun i ↦ φ (algebraMap k A (z i))) ↔
      ∏ z ∈ s, agreeIdeal v (fun i ↦ algebraMap k A (z i)) = ⊤ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨z, hz, hzm⟩ := hm.isPrime.prod_le.1 hle
    let := Ideal.Quotient.field m
    refine h (A ⧸ m) (Ideal.Quotient.mk m) z hz ?_
    rw [map_eq_iff_agreeIdeal_le_ker, Ideal.mk_ker]
    exact hzm
  · intro h K _ φ z hz he
    rw [map_eq_iff_agreeIdeal_le_ker] at he
    have : (⊤ : Ideal A) ≤ RingHom.ker φ :=
      h ▸ (Ideal.prod_le_inf.trans (Finset.inf_le hz)).trans he
    have h1 : (1 : A) ∈ RingHom.ker φ := this trivial
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1

/-- A test object for Hodge cohomology: a `k`-algebra and the basis of a free module over it. -/
structure HodgeTest (k : Type) [CommRing k] where
  baseAlg : Type
  [commRing : CommRing baseAlg]
  [algebra : Algebra k baseAlg]
  Index : Type
  [fintypeIndex : Fintype Index]
  [linearOrderIndex : LinearOrder Index]

attribute [instance] HodgeTest.commRing HodgeTest.algebra HodgeTest.fintypeIndex
  HodgeTest.linearOrderIndex

/-! ## Étale charts -/

/-- A chart of dimension `d`: `m` equations `rows` solved for the `m` variables `solved`, the
variables `free` being the coordinates. After inverting `mult` the chosen rows generate all the
equations. -/
structure EtaleChart (d : ℕ) (F : AffSys k (Fin n)) where
  m : ℕ
  free : Fin d → Fin n
  solved : Fin m → Fin n
  split : Function.Bijective (Sum.elim free solved)
  rows : Fin m → MvPolynomial (Fin n) k
  rows_mem : ∀ r, rows r ∈ F.eqns
  mult : MvPolynomial (Fin n) k
  generates : ∀ q ∈ F.eqns, ∃ N : ℕ, mult ^ N * q ∈ Ideal.span (Set.range rows)

namespace EtaleChart

variable {F : AffSys k (Fin n)} (a : EtaleChart d F)

/-- The Jacobian matrix of the chosen equations in the solved variables. -/
def jacobian : Matrix (Fin a.m) (Fin a.m) (MvPolynomial (Fin n) k) :=
  Matrix.of fun r c ↦ pderiv (a.solved c) (a.rows r)

/-- The function that has to be invertible on the chart. -/
def locusPoly : MvPolynomial (Fin n) k := a.mult * a.jacobian.det

/-- The points of the chart. -/
def Mem (v : Fin n → A) : Prop := F.IsSol v ∧ IsUnit (aeval v a.locusPoly)

lemma Mem.map {a : EtaleChart d F} {v : Fin n → A} (h : a.Mem v) (φ : A →ₐ[k] B) :
    a.Mem fun i ↦ φ (v i) := by
  refine ⟨h.1.map φ, ?_⟩
  rw [← DFunLike.congr_fun (comp_aeval v φ) a.locusPoly, AlgHom.comp_apply]
  exact h.2.map φ

lemma solved_injective : Function.Injective a.solved := fun _ _ h ↦
  Sum.inr_injective (a.split.1 (a₁ := Sum.inr _) (a₂ := Sum.inr _) h)

/-- Shrinking a chart to where `g` is invertible. -/
def away (g : MvPolynomial (Fin n) k) : EtaleChart d F :=
  { a with
    mult := a.mult * g
    generates := fun q hq ↦ by
      obtain ⟨N, hN⟩ := a.generates q hq
      exact ⟨N, by rw [mul_pow, mul_right_comm]; exact Ideal.mul_mem_right _ _ hN⟩ }

lemma mem_away (g : MvPolynomial (Fin n) k) (v : Fin n → A) :
    (a.away g).Mem v ↔ a.Mem v ∧ IsUnit (aeval v g) := by
  have h : (a.away g).locusPoly = a.locusPoly * g := by
    change a.mult * g * a.jacobian.det = a.mult * a.jacobian.det * g
    ring
  simp only [Mem, h, map_mul, IsUnit.mul_iff, and_assoc]

/-- **The coordinates are étale**: along a square-zero extension a point of the chart lifts uniquely
once lifts of its coordinates are prescribed. -/
theorem existsUnique_lift (φ : B →ₐ[k] A) (hφ : Function.Surjective φ)
    (hsq : ∀ x y, φ x = 0 → φ y = 0 → x * y = 0) {v₀ : Fin n → A} (hv : a.Mem v₀)
    (t : Fin d → B) (ht : ∀ i, φ (t i) = v₀ (a.free i)) :
    ∃! v : Fin n → B, a.Mem v ∧ (∀ i, φ (v i) = v₀ i) ∧ ∀ i, v (a.free i) = t i := by
  choose y hy using fun c ↦ hφ (v₀ (a.solved c))
  let e := Equiv.ofBijective _ a.split
  let w : Fin n → B := fun i ↦ Sum.elim t y (e.symm i)
  have hwf (i : Fin d) : w (a.free i) = t i := by
    change Sum.elim t y (e.symm (e (Sum.inl i))) = _
    rw [e.symm_apply_apply]; rfl
  have hws (c : Fin a.m) : w (a.solved c) = y c := by
    change Sum.elim t y (e.symm (e (Sum.inr c))) = _
    rw [e.symm_apply_apply]; rfl
  have hw : (fun i ↦ φ (w i)) = v₀ := by
    funext i
    obtain ⟨s, rfl⟩ := a.split.2 i
    rcases s with s | s
    · rw [Sum.elim_inl, hwf, ht]
    · rw [Sum.elim_inr, hws, hy]
  have hunit : IsUnit (aeval v₀ a.mult) ∧ IsUnit (aeval v₀ a.jacobian.det) := by
    have := hv.2
    rwa [locusPoly, map_mul, IsUnit.mul_iff] at this
  have hrange (i : Fin n) : i ∉ Set.range a.solved ↔ i ∈ Set.range a.free := by
    obtain ⟨s, rfl⟩ := a.split.2 i
    have hne (x : Fin d) (c : Fin a.m) : a.free x ≠ a.solved c := fun h ↦
      Sum.inl_ne_inr (a.split.1 (a₁ := Sum.inl x) (a₂ := Sum.inr c) h)
    rcases s with s | s
    · simp only [Sum.elim_inl, Set.mem_range_self, iff_true]
      rintro ⟨c, hc⟩; exact hne s c hc.symm
    · simp only [Sum.elim_inr, Set.mem_range_self, not_true_eq_false, false_iff]
      rintro ⟨x, hx⟩; exact hne x s hx
  obtain ⟨v, ⟨h0, h1, h2⟩, huniq⟩ := newton_lift a.solved_injective a.rows φ hφ hsq w
    (fun r ↦ by rw [hw]; exact hv.1 _ (a.rows_mem r))
    (by
      rw [hw]
      have := hunit.2
      rw [AlgHom.map_det] at this
      exact this)
  have hv1 (i : Fin n) : φ (v i) = v₀ i := by rw [h1]; exact congrFun hw i
  have hlift (p : MvPolynomial (Fin n) k) (hp : IsUnit (aeval v₀ p)) : IsUnit (aeval v p) := by
    refine isUnit_of_isUnit_map_of_sq_zero φ.toRingHom hφ hsq ?_
    change IsUnit (φ (aeval v p))
    rw [← AlgHom.comp_apply, comp_aeval]
    simpa only [hv1] using hp
  have hsol : F.IsSol v := fun q hq ↦ by
    obtain ⟨N, hN⟩ := a.generates q hq
    have hle : Ideal.span (Set.range a.rows) ≤ RingHom.ker (aeval (R := k) v).toRingHom :=
      Ideal.span_le.2 (by rintro _ ⟨r, rfl⟩; exact h0 r)
    have := hle hN
    rw [RingHom.mem_ker] at this
    change aeval v (a.mult ^ N * q) = 0 at this
    rw [map_mul, map_pow] at this
    exact ((hlift _ hunit.1).pow N).mul_right_eq_zero.1 this
  refine ⟨v, ⟨⟨hsol, ?_⟩, hv1, fun i ↦ ?_⟩, fun v' ⟨hm, h1', h2'⟩ ↦ huniq v' ⟨?_, ?_, ?_⟩⟩
  · rw [locusPoly, map_mul]
    exact (hlift _ hunit.1).mul (hlift _ hunit.2)
  · rw [h2 _ ((hrange _).2 ⟨i, rfl⟩), hwf]
  · exact fun r ↦ hm.1 _ (a.rows_mem r)
  · exact fun i ↦ (h1' i).trans (congrFun hw i).symm
  · intro i hi
    obtain ⟨x, rfl⟩ := (hrange i).1 hi
    rw [h2', hwf]

/-- Two lifts with the same reduction and the same coordinates are equal. -/
lemma lift_unique (φ : B →ₐ[k] A) (hφ : Function.Surjective φ)
    (hsq : ∀ x y, φ x = 0 → φ y = 0 → x * y = 0) {v w : Fin n → B} (hv : a.Mem v) (hw : a.Mem w)
    (h : ∀ i, φ (v i) = φ (w i)) (hc : ∀ i, v (a.free i) = w (a.free i)) : v = w :=
  (a.existsUnique_lift φ hφ hsq (hv.map φ) (fun i ↦ v (a.free i)) fun _ ↦ rfl).unique
    ⟨hv, fun _ ↦ rfl, fun _ ↦ rfl⟩ ⟨hw, fun i ↦ (h i).symm, fun i ↦ (hc i).symm⟩

/-- Over `ℂ` the coordinates are local coordinates in the sense of the implicit function theorem. -/
lemma exists_analytic_parametrisation [Algebra k ℂ] {v₀ : Fin n → ℂ} (hv : a.Mem v₀) :
    ∃ g : (Fin d → ℂ) → Fin n → ℂ, AnalyticAt ℂ g (v₀ ∘ a.free) ∧ g (v₀ ∘ a.free) = v₀ ∧
      ∀ᶠ t in nhds (v₀ ∘ a.free), a.Mem (g t) ∧ g t ∘ a.free = t := by
  sorry -- analytic implicit function theorem for `a.rows`; the other equations follow from `generates`

end EtaleChart

/-! ## Smoothness and atlases -/

/-- Every field-valued solution lies in some chart (Jacobian criterion). -/
def IsChartCovered (d : ℕ) (F : AffSys k (Fin n)) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (v : Fin n → K), F.IsSol v →
    ∃ a : EtaleChart d F, aeval v a.locusPoly ≠ 0

/-- Finitely many charts whose Jacobian functions and the equations generate the unit ideal. -/
def HasAtlas (d : ℕ) (F : AffSys k (Fin n)) : Prop :=
  ∃ (N : ℕ) (a : Fin N → EtaleChart d F),
    Ideal.span ((F.eqns : Set (MvPolynomial (Fin n) k)) ∪ Set.range fun i ↦ (a i).locusPoly) = ⊤

/-- An atlas covers the points with values in every local ring. -/
lemma HasAtlas.exists_mem [IsLocalRing A] {F : AffSys k (Fin n)} (h : HasAtlas d F)
    {v : Fin n → A} (hv : F.IsSol v) :
    ∃ (N : ℕ) (a : Fin N → EtaleChart d F) (i : Fin N), (a i).Mem v := by
  obtain ⟨N, a, ha⟩ := h
  refine ⟨N, a, ?_⟩
  by_contra hc
  have hle : Ideal.span ((F.eqns : Set (MvPolynomial (Fin n) k)) ∪
      Set.range fun i ↦ (a i).locusPoly) ≤
      (IsLocalRing.maximalIdeal A).comap (aeval (R := k) v).toRingHom := by
    rw [Ideal.span_le]
    rintro p (hp | ⟨i, rfl⟩)
    · change aeval v p ∈ IsLocalRing.maximalIdeal A
      rw [hv p hp]; exact zero_mem _
    · exact fun hu ↦ hc ⟨i, hv, hu⟩
  rw [ha] at hle
  have h1 := hle (Submodule.mem_top (x := 1))
  rw [Ideal.mem_comap, map_one] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- **Smooth implies finitely many charts.** -/
theorem IsChartCovered.hasAtlas {F : AffSys k (Fin n)} (h : IsChartCovered d F) :
    HasAtlas d F := by
  classical
  set S : Set (MvPolynomial (Fin n) k) :=
    (F.eqns : Set (MvPolynomial (Fin n) k)) ∪ Set.range fun a : EtaleChart d F ↦ a.locusPoly
  have htop : Ideal.span S = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    let := Ideal.Quotient.field M
    let v : Fin n → MvPolynomial (Fin n) k ⧸ M := fun i ↦ Ideal.Quotient.mk M (X i)
    have hev (p : MvPolynomial (Fin n) k) : aeval v p = Ideal.Quotient.mk M p :=
      (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k M)) p).symm
    have hv : F.IsSol v := fun q hq ↦ by
      rw [hev, Ideal.Quotient.eq_zero_iff_mem]
      exact hle (Ideal.subset_span (Or.inl hq))
    obtain ⟨a, ha⟩ := h _ v hv
    refine ha ?_
    rw [hev, Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (Or.inr ⟨a, rfl⟩))
  obtain ⟨T, hT, h1⟩ := Submodule.mem_span_finite_of_mem_span
    (show (1 : MvPolynomial (Fin n) k) ∈ Submodule.span (MvPolynomial (Fin n) k) S by
      change 1 ∈ Ideal.span S
      rw [htop]; trivial)
  have hch : ∀ p ∈ T.filter (· ∉ F.eqns), ∃ a : EtaleChart d F, a.locusPoly = p := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact (hT hp.1).resolve_left hp.2
  choose c hc using hch
  let s : Finset (EtaleChart d F) := (T.filter (· ∉ F.eqns)).attach.image fun p ↦ c p.1 p.2
  refine ⟨s.card, fun i ↦ (s.equivFin.symm i).1, (Ideal.eq_top_iff_one _).2 ?_⟩
  refine Submodule.span_le.2 (fun p hp ↦ ?_) h1
  by_cases hq : p ∈ F.eqns
  · exact Ideal.subset_span (Or.inl hq)
  have hp' : p ∈ T.filter (· ∉ F.eqns) := Finset.mem_filter.2 ⟨hp, hq⟩
  have hs : c p hp' ∈ s := Finset.mem_image.2 ⟨⟨p, hp'⟩, Finset.mem_attach _ _, rfl⟩
  exact Ideal.subset_span (Or.inr ⟨s.equivFin ⟨_, hs⟩, by simp [hc]⟩)

/-- Over a local ring each coordinate, or the coordinate plus one, is invertible: the charts can be
taken étale over a torus. -/
lemma exists_shift_isUnit [IsLocalRing A] (v : Fin d → A) :
    ∃ S : Finset (Fin d), ∀ j, IsUnit (v j + if j ∈ S then 1 else 0) := by
  classical
  refine ⟨Finset.univ.filter fun j ↦ ¬IsUnit (v j), fun j ↦ ?_⟩
  by_cases h : IsUnit (v j)
  · simpa [h] using h
  · simp only [Finset.mem_filter, Finset.mem_univ, h, not_false_eq_true, and_self, if_true]
    refine (IsLocalRing.isUnit_or_isUnit_of_add_one
      (a := v j + 1) (b := -v j) (by ring)).resolve_right ?_
    simpa using h

/-! ## Mayer–Vietoris induction over a cover by basic open sets -/

/-- A property of finite unions `⋃ D(h)` is closed if it passes to a union from the two parts and
their intersection. -/
def IsClosedUnionClass {R : Type*} [Mul R] [DecidableEq R] (P : Finset R → Prop) : Prop :=
  ∀ U V, P U → P V → P (Finset.image₂ (· * ·) U V) → P (U ∪ V)

/-- A closed property that holds on every basic open set of a multiplicative family holds on every
finite union of its members. -/
theorem IsClosedUnionClass.of_singletons {R : Type*} [CommMonoid R] [DecidableEq R]
    {P : Finset R → Prop} (hP : IsClosedUnionClass P) (M : Submonoid R) (h0 : P ∅)
    (h1 : ∀ h ∈ M, P {h}) (U : Finset R) (hU : ∀ h ∈ U, h ∈ M) : P U := by
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact h0
    have hlt : (U.erase a).card < n := hn ▸ Finset.card_erase_lt_of_mem ha
    have hsub : ∀ h ∈ U.erase a, h ∈ M := fun h hh ↦ hU h (Finset.mem_of_mem_erase hh)
    have hint : P (Finset.image₂ (· * ·) {a} (U.erase a)) := by
      rw [Finset.image₂_singleton_left]
      refine ih _ (Finset.card_image_le.trans_lt hlt) _ (fun x hx ↦ ?_) rfl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
      exact M.mul_mem (hU a ha) (hsub b hb)
    have := hP {a} (U.erase a) (h1 a (hU a ha)) (ih _ hlt _ hsub rfl) hint
    rwa [← Finset.insert_eq, Finset.insert_erase ha] at this

/-- An atlas gives a finite union of charts on which closed properties can be checked chart by
chart. -/
theorem HasAtlas.exists_isCharting [DecidableEq (MvPolynomial (Fin n) k)]
    {F : AffSys k (Fin n)} (h : HasAtlas d F) :
    ∃ U : Finset (MvPolynomial (Fin n) k),
      Ideal.span ((F.eqns : Set (MvPolynomial (Fin n) k)) ∪ (U : Set (MvPolynomial (Fin n) k))) = ⊤ ∧
      ∀ P : Finset (MvPolynomial (Fin n) k) → Prop, IsClosedUnionClass P → P ∅ →
        (∀ g ∈ Submonoid.closure (U : Set (MvPolynomial (Fin n) k)), P {g}) → P U := by
  obtain ⟨N, a, ha⟩ := h
  refine ⟨Finset.univ.image fun i ↦ (a i).locusPoly, by simpa using ha, fun P hP h0 h1 ↦ ?_⟩
  exact hP.of_singletons _ h0 h1 _ fun g hg ↦ Submonoid.subset_closure hg

/-- A system is charted (of some dimension) if it has an atlas. -/
def IsCharted (F : AffSys k (Fin n)) : Prop := ∃ d, HasAtlas d F

end New.Variety

end
