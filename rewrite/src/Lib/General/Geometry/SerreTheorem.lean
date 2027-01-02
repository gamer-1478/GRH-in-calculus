import Lib.General.Geometry.ProjectiveSpace
import Lib.General.Algebra.MultivariatePolynomials

/-!
# Frobenius, saturation and sections of powers of an embedding

Model. Base change maps the coefficients of the forms; Frobenius raises coordinates to the power
`l^f`. Sections of the `m`-th power of an embedding are homogeneous polynomials of degree `m` for
large `m`; the algebra behind it is a saturation statement about spans of products of a finite
family `x`, proved with finitely many generators of an ideal of the polynomial ring.
-/

noncomputable section

open MvPolynomial

/-! ## Base change -/

namespace New

variable {k k' : Type} [CommRing k] [CommRing k'] {ι : Type} {κ : Type}

def Form.map (φ : k →+* k') (F : Form k ι) : Form k' ι :=
  ⟨MvPolynomial.map φ F.poly, F.deg, F.isHom.map φ⟩

def Frac.map (φ : k →+* k') (F : Frac k ι) : Frac k' ι :=
  ⟨MvPolynomial.map φ F.num, MvPolynomial.map φ F.den, F.deg, F.num_hom.map φ, F.den_hom.map φ⟩

open scoped Classical in
def ProjVar.map (φ : k →+* k') (V : ProjVar k ι) : ProjVar k' ι := ⟨V.eqns.image (Form.map φ)⟩

/-- A `k'`-test ring regarded as a `k`-test ring through `φ`. -/
abbrev TestRing.restrict (φ : k →+* k') (T : TestRing k') : TestRing k :=
  { A := T.A
    commRing := inferInstanceAs (CommRing T.A)
    isLocal := inferInstanceAs (IsLocalRing T.A)
    algebra := ((algebraMap k' T.A).comp φ).toAlgebra }

lemma aeval_map_restrict (φ : k →+* k') (T : TestRing k') (p : MvPolynomial ι k) (v : ι → T.A) :
    aeval (R := k') v (MvPolynomial.map φ p) = aeval (R := k) (S₁ := (T.restrict φ).A) v p := by
  rw [aeval_def, aeval_def, eval₂_map]
  rfl

namespace ProjVar

lemma isPoint_map_iff (φ : k →+* k') (V : ProjVar k ι) (T : TestRing k') (v : ι → T.A) :
    (V.map φ).IsPoint v ↔ V.IsPoint (A := (T.restrict φ).A) v := by
  classical
  have h (q : Form k ι) : (q.map φ).eval v = q.eval (A := (T.restrict φ).A) v :=
    aeval_map_restrict φ T q.poly v
  refine and_congr_left' ⟨fun hs q hq ↦ ?_, fun hs q hq ↦ ?_⟩
  · rw [← h]; exact hs _ (Finset.mem_image_of_mem _ hq)
  · obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hq
    rw [h]; exact hs q hq'

end ProjVar

/-- Base change of a cocycle. -/
def LineBundle.map (φ : k →+* k') {V : ProjVar k ι} (L : LineBundle V κ) :
    LineBundle (V.map φ) κ :=
  have hF (T : TestRing k') (v : ι → T.A) (F : Form k ι) :
      (F.map φ).eval v = F.eval (A := (T.restrict φ).A) v := aeval_map_restrict φ T F.poly v
  have hD (T : TestRing k') (v : ι → T.A) (F : Frac k ι) :
      (F.map φ).Den v ↔ F.Den (A := (T.restrict φ).A) v := by
    simp only [Frac.Den, Frac.map, aeval_map_restrict φ T]
  have hE (T : TestRing k') (v : ι → T.A) (F : Frac k ι) :
      (F.map φ).eval v = F.eval (A := (T.restrict φ).A) v := by
    simp only [Frac.eval, Frac.map, aeval_map_restrict φ T]
  { chart := fun i ↦ (L.chart i).map φ
    transition := fun i j ↦ (L.transition i j).map φ
    cover := fun T v hv ↦ by
      obtain ⟨i, hi⟩ := L.cover (T.restrict φ) v ((V.isPoint_map_iff φ T v).1 hv)
      exact ⟨i, by unfold LandsIn at hi ⊢; rw [hF]; exact hi⟩
    regular := fun T v hv i j hi hj ↦ by
      unfold LandsIn at hi hj
      rw [hF] at hi hj
      have hi' : LandsIn (A := (T.restrict φ).A) v (L.chart i) := hi
      have hj' : LandsIn (A := (T.restrict φ).A) v (L.chart j) := hj
      exact (hD T v (L.transition i j)).2
        (L.regular (T.restrict φ) v ((V.isPoint_map_iff φ T v).1 hv) i j hi' hj')
    transition_self := fun T v hv i hi ↦ by
      unfold LandsIn at hi
      rw [hF] at hi
      have hi' : LandsIn (A := (T.restrict φ).A) v (L.chart i) := hi
      rw [hE T v (L.transition i i)]
      exact L.transition_self (T.restrict φ) v ((V.isPoint_map_iff φ T v).1 hv) i hi'
    transition_trans := fun T v hv i j l hi hj hl ↦ by
      unfold LandsIn at hi hj hl
      rw [hF] at hi hj hl
      have hi' : LandsIn (A := (T.restrict φ).A) v (L.chart i) := hi
      have hj' : LandsIn (A := (T.restrict φ).A) v (L.chart j) := hj
      have hl' : LandsIn (A := (T.restrict φ).A) v (L.chart l) := hl
      rw [hE T v (L.transition i j), hE T v (L.transition j l), hE T v (L.transition i l)]
      exact L.transition_trans (T.restrict φ) v ((V.isPoint_map_iff φ T v).1 hv) i j l hi' hj' hl' }

end New

namespace New.Variety

/-! ## Frobenius -/

/-- In an algebra over a ring of characteristic `l`, `l = 0`. -/
lemma natCast_eq_zero_of_over_charP {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {l : ℕ} [CharP k l] : (l : A) = 0 := by
  rw [← map_natCast (algebraMap k A), CharP.cast_eq_zero, map_zero]

section Frobenius

variable {k : Type} {l : ℕ} [CommRing k] [CharP k l] [Fact l.Prime] (f : ℕ) {ι : Type}

/-- `c ↦ c^(l^f)` on the base ring. -/
abbrev baseFrob (k : Type) [CommRing k] (l : ℕ) [CharP k l] [Fact l.Prime] (f : ℕ) : k →+* k :=
  frobPow (p := l) (CharP.cast_eq_zero k l) f

/-- The twisted polynomial at the powered vector is the power of the value. -/
lemma aeval_map_frob {A : Type*} [CommRing A] [Algebra k A] (p : MvPolynomial ι k) (v : ι → A) :
    aeval (fun i ↦ v i ^ l ^ f) (MvPolynomial.map (baseFrob k l f) p) = aeval v p ^ l ^ f := by
  let φ : A →+* A := frobPow (p := l) (natCast_eq_zero_of_over_charP (k := k)) f
  have h : (algebraMap k A).comp (baseFrob k l f) = φ.comp (algebraMap k A) :=
    RingHom.ext fun c ↦ map_pow (algebraMap k A) c _
  change _ = φ (aeval v p)
  rw [aeval_def, aeval_def, eval₂_map, h, eval₂_comp_left φ]
  rfl

/-- The relative `l^f`-Frobenius `V → V^(l^f)`, raising every coordinate to the power `l^f`. -/
def absFrobenius (V : ProjVar k ι) : Mor V (V.map (baseFrob k l f)) where
  κ := ι
  chart := Form.var
  tup _ j := ⟨X j ^ l ^ f, l ^ f, by simpa using (isHomogeneous_X k j).pow (l ^ f)⟩
  deg _ := l ^ f
  deg_tup _ _ := rfl
  cover _ v h := by simpa [LandsIn] using h.2
  maps T v h c hc := by
    classical
    have e (j : ι) : (⟨X j ^ l ^ f, l ^ f, by simpa using (isHomogeneous_X k j).pow (l ^ f)⟩ :
        Form k ι).eval v = v j ^ l ^ f := by simp [Form.eval]
    simp only [e]
    simp only [LandsIn, Form.eval_var] at hc
    refine ⟨fun q hq ↦ ?_, c, hc.pow _⟩
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 hq
    change aeval _ (MvPolynomial.map _ q.poly) = 0
    rw [aeval_map_frob]
    have h0 : aeval v q.poly = 0 := h.1 q hq'
    rw [h0, zero_pow (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)]
  glue _ _ _ _ _ _ _ := Proportional.refl _

/-- Frobenius commutes with every morphism: `g^(q) (v^q) = (g v)^q`. -/
lemma absFrobenius_comm {ι' : Type} {V : ProjVar k ι} {W : ProjVar k ι'} (g : Mor V W) (c : g.κ)
    {A : Type*} [CommRing A] [Algebra k A] (v : ι → A) (j : ι') :
    ((g.tup c j).map (baseFrob k l f)).eval (fun i ↦ v i ^ l ^ f) = g.app c v j ^ l ^ f :=
  aeval_map_frob f _ v

/-- Frobenius does not move points: the same forms vanish (in a reduced ring). -/
lemma absFrobenius_apply {A : Type*} [CommRing A] [IsReduced A] [Algebra k A]
    (F : Form k ι) (v : ι → A) :
    (F.map (baseFrob k l f)).eval (fun i ↦ v i ^ l ^ f) = 0 ↔ F.eval v = 0 := by
  change aeval _ (MvPolynomial.map _ F.poly) = 0 ↔ _
  rw [aeval_map_frob]
  exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)

/-- The Frobenius pull-back multiplies classes by `l^f`: the cocycle becomes `g^(l^f)`. -/
lemma picClass_pull_absFrobenius {V : ProjVar k ι} {κ : Type} (L : LineBundle V κ) :
    l ^ f • L.picClass = ((L.map (baseFrob k l f)).pull (absFrobenius f V)).picClass := by
  have hq : l ^ f ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have hF (T : TestRing k) (v : ι → T.A) (i : κ) (c : ι) :
      (((L.map (baseFrob k l f)).chart i).subst ((absFrobenius f V).tup c)
        ((absFrobenius f V).deg c) ((absFrobenius f V).deg_tup c)).eval v =
        (L.chart i).eval v ^ l ^ f := by
    rw [Form.eval_subst]
    have e : (fun j ↦ ((absFrobenius f V).tup c j).eval v) = fun j ↦ v j ^ l ^ f := by
      funext j; simp [absFrobenius, Form.eval]
    rw [e]
    exact aeval_map_frob f _ v
  rw [← L.picClass_pow (l ^ f)]
  symm
  refine LineBundle.picClass_eq_of_le (L.pow (l ^ f)) _ (fun p _ ↦ p.1) (fun T v hv a h ↦ ?_)
    fun T v hv a b ha hb ↦ ?_
  · simp only [LineBundle.pull, LandsIn, Form.eval_mul, IsUnit.mul_iff] at h
    have h2 := h.2
    erw [hF] at h2
    rw [isUnit_pow_iff hq] at h2
    exact (LineBundle.landsIn_prodChart (fun _ : Fin (l ^ f) ↦ L) _).2 fun _ ↦ h2
  · simp only [LineBundle.pull, LandsIn, Form.eval_mul, IsUnit.mul_iff] at ha hb
    have ha2 := ha.2
    have hb2 := hb.2
    erw [hF] at ha2 hb2
    rw [isUnit_pow_iff hq] at ha2 hb2
    have hd := L.regular T v hv _ _ ha2 hb2
    change (((L.map (baseFrob k l f)).transition a.1 b.1).subst _ _ _).eval v =
      (Frac.prod _ _).eval v
    rw [Frac.eval_subst, Frac.eval_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have e : (fun j ↦ ((absFrobenius f V).tup a.2 j).eval v) = fun j ↦ v j ^ l ^ f := by
      funext j; simp [absFrobenius, Form.eval]
    erw [e]
    let φ : T.A →+* T.A := frobPow (p := l) (natCast_eq_zero_of_over_charP (k := k)) f
    change _ = φ ((L.transition a.1 b.1).eval v)
    change aeval _ (MvPolynomial.map _ _) * Ring.inverse (aeval _ (MvPolynomial.map _ _)) = _
    rw [aeval_map_frob, aeval_map_frob, Frac.eval, map_mul, map_ringInverse_of_isUnit φ hd]
    rfl

end Frobenius

end New.Variety

/-! ## Saturation -/

namespace New.ThetaTori

/-- The span of all products of `m` members of the family `x`. -/
abbrev formSpan (k : Type*) {F ι : Type*} [CommRing k] [CommRing F] [Algebra k F] (x : ι → F)
    (m : ℕ) : Submodule k F := Submodule.span k (Set.range x) ^ m

/-- Degree `m` forms evaluate onto `formSpan k x m`. -/
lemma map_homogeneousSubmodule_eq_formSpan (k : Type*) {F ι : Type*} [CommRing k] [CommRing F]
    [Algebra k F] (x : ι → F) (m : ℕ) :
    (homogeneousSubmodule ι k m).map (aeval x).toLinearMap = formSpan k x m := by
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X, Submodule.map_pow,
    Submodule.map_span, ← Set.range_comp]
  congr 3
  ext i
  simp

end New.ThetaTori

namespace New.Variety

open New.ThetaTori Filter

lemma homogeneousComponent_mul_of_isHomogeneous {ι k : Type*} [CommRing k]
    (c g : MvPolynomial ι k) {d n : ℕ} (hg : g.IsHomogeneous d) (hd : d ≤ n) :
    homogeneousComponent n (c * g) = homogeneousComponent (n - d) c * g := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent c, Finset.sum_mul, map_sum]
  have h (i : ℕ) : homogeneousComponent n (homogeneousComponent i c * g) =
      if i = n - d then homogeneousComponent i c * g else 0 := by
    have hm : homogeneousComponent i c * g ∈ homogeneousSubmodule ι k (i + d) :=
      (homogeneousComponent_isHomogeneous i c).mul hg
    rw [homogeneousComponent_of_mem hm]
    exact if_congr (by omega) rfl rfl
  simp only [h, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hm
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]

/-- Cancellation: for large `D`, if `f * x j` is a form of degree `D+1` for all `j`, then `f` is a
form of degree `D`. -/
lemma eventually_mem_formSpan_of_mul {k F ι : Type*} [CommRing k] [IsNoetherianRing k]
    [Finite ι] [CommRing F] [Algebra k F] (x : ι → F) {r : ι} (hr : x r = 1) :
    ∀ᶠ D : ℕ in atTop, ∀ f : F,
      (∀ j : ι, f * x j ∈ formSpan k x (D + 1)) → f ∈ formSpan k x D := by
  classical
  -- Homogeneous `g` of degree `d` whose value times every `x j` is still of degree `d`.
  let G : Set (MvPolynomial ι k) :=
    {g | ∃ d, g.IsHomogeneous d ∧ ∀ j, aeval x g * x j ∈ formSpan k x d}
  have hfg : (Ideal.span G).FG := IsNoetherian.noetherian _
  obtain ⟨t, ht, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset G).1 hfg
  have hd (g : t) : ∃ d, (g.1).IsHomogeneous d ∧ ∀ j, aeval x g.1 * x j ∈ formSpan k x d :=
    ht g.2
  choose d hdhom hdmem using hd
  refine eventually_atTop.2 ⟨t.attach.sup d, fun D hD f hf ↦ ?_⟩
  obtain ⟨p, hp, hpf⟩ : f ∈ (homogeneousSubmodule ι k (D + 1)).map (aeval x).toLinearMap := by
    rw [map_homogeneousSubmodule_eq_formSpan]
    simpa [hr] using hf r
  change aeval x p = f at hpf
  have hpG : p ∈ G := ⟨D + 1, hp, fun j ↦ hpf ▸ hf j⟩
  have hpt : p ∈ Submodule.span (MvPolynomial ι k) (t : Set (MvPolynomial ι k)) :=
    hspan ▸ Ideal.subset_span hpG
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hpt
  -- Take the degree `D+1` part of `p = ∑ c g g`.
  have hsum : p = ∑ g ∈ t.attach, homogeneousComponent (D + 1) (c g.1 * g.1) := by
    rw [Finset.sum_attach t fun g ↦ homogeneousComponent (D + 1) (c g * g), ← map_sum]
    simp only [smul_eq_mul] at hc
    have hm : p ∈ homogeneousSubmodule ι k (D + 1) := hp
    rw [hc, homogeneousComponent_of_mem hm, if_pos rfl]
  rw [← hpf, hsum, map_sum]
  refine Submodule.sum_mem _ fun g _ ↦ ?_
  have hle : d g ≤ D := (Finset.le_sup (Finset.mem_attach t g)).trans hD
  rw [homogeneousComponent_mul_of_isHomogeneous _ _ (hdhom g) (by omega), map_mul, mul_comm]
  -- `g(x) * W_(a+1) ⊆ W_(d+a)`, where `a + 1 = D + 1 - d`.
  obtain ⟨a, ha⟩ : ∃ a, D + 1 - d g = a + 1 := ⟨D - d g, by omega⟩
  have hw : aeval x (homogeneousComponent (D + 1 - d g) (c g.1)) ∈ formSpan k x (a + 1) := by
    rw [← ha, ← map_homogeneousSubmodule_eq_formSpan]
    exact Submodule.mem_map_of_mem (homogeneousComponent_mem _ _)
  have hD' : D = d g + a := by omega
  have key : Submodule.span k {aeval x g.1} * formSpan k x (a + 1) ≤ formSpan k x D := by
    simp only [formSpan, hD']
    rw [pow_succ', ← mul_assoc, pow_add]
    refine mul_le_mul' ?_ le_rfl
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩
    exact hdmem g j
  exact key (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hw)

/-- Saturation: for large `D`, if for every `i` some `f * x i ^ N` is a form of degree `D+N`, then
`f` is a form of degree `D`. -/
lemma eventually_mem_formSpan_of_mul_pow {k F ι : Type*} [CommRing k] [IsNoetherianRing k]
    [Finite ι] [CommRing F] [Algebra k F] (x : ι → F) {r : ι} (hr : x r = 1) :
    ∀ᶠ D : ℕ in atTop, ∀ f : F,
      (∀ i : ι, ∃ N : ℕ, f * x i ^ N ∈ formSpan k x (D + N)) → f ∈ formSpan k x D := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, cancel⟩ := eventually_atTop.1 (eventually_mem_formSpan_of_mul (k := k) x hr)
  have step (j : ι) {m : ℕ} {y : F} (hy : y ∈ formSpan k x m) : y * x j ∈ formSpan k x (m + 1) := by
    rw [formSpan, pow_succ]
    exact Submodule.mul_mem_mul hy (Submodule.subset_span ⟨j, rfl⟩)
  -- Induction on the total exponent.
  have main : ∀ s D, c ≤ D → ∀ f : F, ∀ N : ι → ℕ, ∑ i, N i = s →
      (∀ i, f * x i ^ N i ∈ formSpan k x (D + N i)) → f ∈ formSpan k x D := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro D hD f N hs hf
      by_cases h0 : ∀ i, N i = 0
      · simpa [h0 r] using hf r
      refine cancel D hD f fun j ↦ ?_
      rcases h : N j with _ | n
      · exact step j (by simpa [h] using hf j)
      have hlt : ∑ i, Function.update N j n i < s := by
        rw [← hs]
        refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, by simp [h]⟩
        rcases eq_or_ne i j with rfl | hij
        · simp [h]
        · simp [Function.update_of_ne hij]
      refine ih _ hlt (D + 1) (by omega) (f * x j) _ rfl fun i ↦ ?_
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_self, mul_assoc, ← pow_succ', show D + 1 + n = D + N i by omega, ← h]
        exact hf i
      · rw [Function.update_of_ne hij, mul_right_comm, add_right_comm]
        exact step j (hf i)
  refine eventually_atTop.2 ⟨c, fun D hD f hf ↦ ?_⟩
  choose N hN using hf
  exact main _ D hD f N rfl hN

/-! ## Sections of high powers -/

/-- `V` has a generic point: a field point at which only the forms vanishing on all of `V` vanish. -/
def IsIntegral {k ι : Type} [CommRing k] (V : ProjVar k ι) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (v₀ : ι → K), V.IsPoint v₀ ∧
    ∀ Q : Form k ι, Q.eval v₀ = 0 → ∀ (T : TestRing k) (v : ι → T.A), V.IsPoint v → Q.eval v = 0

/-- Serre: after base change to a noetherian `k`, for large `m` every section of `O(m)` on an
integral zero set is a homogeneous polynomial of degree `m`: `s_c = P(v) / ∏ v_(c a)`. -/
lemma eventually_span_coordSection {F k ι : Type} [Field F] [CommRing k] [IsNoetherianRing k]
    [Algebra F k] [Finite ι] (V : ProjVar F ι) (hV : IsIntegral V) :
    ∀ᶠ m : ℕ in atTop, ∀ s : (Fin m → ι) → Frac k ι,
      ((V.map (algebraMap F k)).hyperplaneBundle.pow m).IsSection s →
      ∃ P : MvPolynomial ι k, P.IsHomogeneous m ∧
        ∀ (T : TestRing k) (v : ι → T.A), (V.map (algebraMap F k)).IsPoint v →
          ∀ c : Fin m → ι, (∀ a, IsUnit (v (c a))) →
            (s c).eval v = aeval v P * Ring.inverse (∏ a, v (c a)) := by
  sorry -- in the chart ring `k[X]/(I, X_r - 1)`: the value `s (r,…,r)` satisfies the hypothesis of
        -- `eventually_mem_formSpan_of_mul_pow`, using that `X_i ≠ 0` is a nonzerodivisor (integral)

end New.Variety

end
