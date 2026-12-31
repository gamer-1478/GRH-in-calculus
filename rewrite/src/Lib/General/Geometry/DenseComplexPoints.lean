import Lib.General.Geometry.ProjectiveSpace

/-!
# Dense families of complex points: vanishing forms, closures, separation, arcs

Model. A family of vectors `ξ z ∈ ℂ^ι` solving the equations of `V` is dense if a form vanishing at
all of them vanishes on every reduced point of `V`, and separating if it vanishes on every point.
Identities are then checked at the `ξ z`: clear denominators to get a form.
-/

noncomputable section

open MvPolynomial

namespace New

variable {k : Type} [CommRing k] [Algebra k ℂ] {ι ι' κ Z : Type} {V : ProjVar k ι}
  {W : ProjVar k ι'}

/-- `ℂ` as a ring of values. -/
abbrev TestRing.complex (k : Type) [CommRing k] [Algebra k ℂ] : TestRing k := ⟨ℂ⟩

/-- A form vanishing at all `ξ z` vanishes on the reduced points of `V`. -/
def IsDenseFamily (V : ProjVar k ι) (ξ : Z → ι → ℂ) : Prop :=
  (∀ z, V.IsPoint (ξ z)) ∧ ∀ F : Form k ι, (∀ z, F.eval (ξ z) = 0) →
    ∀ (T : TestRing k), IsReduced T.A → ∀ v : ι → T.A, V.IsPoint v → F.eval v = 0

/-- A form vanishing at all `ξ z` vanishes on all points of `V`. -/
def IsSeparatingFamily (V : ProjVar k ι) (ξ : Z → ι → ℂ) : Prop :=
  (∀ z, V.IsPoint (ξ z)) ∧ ∀ F : Form k ι, (∀ z, F.eval (ξ z) = 0) →
    ∀ (T : TestRing k) (v : ι → T.A), V.IsPoint v → F.eval v = 0

lemma IsSeparatingFamily.isDense {ξ : Z → ι → ℂ} (h : IsSeparatingFamily V ξ) :
    IsDenseFamily V ξ :=
  ⟨h.1, fun F hF T _ v hv ↦ h.2 F hF T v hv⟩

/-- The closure of a family: add to `V` generators of all forms vanishing on it. -/
lemma exists_reduced_closure [IsNoetherianRing k] [Finite ι] (ξ : Z → ι → ℂ)
    (hξ : ∀ z, V.IsPoint (ξ z)) :
    ∃ Y : ProjVar k ι, (∀ q ∈ V.eqns, q ∈ Y.eqns) ∧ IsSeparatingFamily Y ξ := by
  classical
  let S : Set (MvPolynomial ι k) := {p | ∃ F : Form k ι, F.poly = p ∧ ∀ z, F.eval (ξ z) = 0}
  have hfg : (Ideal.span S).FG := IsNoetherian.noetherian _
  obtain ⟨t, ht, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 hfg
  have hF (p : t) : ∃ F : Form k ι, F.poly = p.1 ∧ ∀ z, F.eval (ξ z) = 0 := ht p.2
  choose G hG hG0 using hF
  refine ⟨⟨V.eqns ∪ t.attach.image G⟩, fun q hq ↦ Finset.mem_union_left _ hq,
    fun z ↦ ⟨fun q hq ↦ ?_, (hξ z).2⟩, fun F hFξ T v hv ↦ ?_⟩
  · rcases Finset.mem_union.1 hq with hq | hq
    · exact (hξ z).1 q hq
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hq
      exact hG0 p z
  · have hmem : F.poly ∈ Ideal.span S := Ideal.subset_span ⟨F, rfl, hFξ⟩
    have hle : Ideal.span S ≤ RingHom.ker (aeval (R := k) v).toRingHom := by
      change Submodule.span (MvPolynomial ι k) S ≤ _
      rw [hspan]
      refine Submodule.span_le.2 fun p hp ↦ ?_
      have := hv.1 (G ⟨p, hp⟩)
        (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, Finset.mem_attach _ _, rfl⟩))
      simpa [Form.eval, hG] using this
    exact hle hmem

/-- Difference of two ratios, cleared of denominators. -/
lemma Frac.cross_sub {A : Type*} [CommRing A] [Algebra k A] {P Q : Frac k ι} {v : ι → A}
    (hP : P.Den v) (hQ : Q.Den v) :
    aeval v P.num * aeval v Q.den - aeval v Q.num * aeval v P.den =
      (P.eval v - Q.eval v) * (aeval v P.den * aeval v Q.den) := by
  have h (R : Frac k ι) (hR : R.Den v) : aeval v R.num = R.eval v * aeval v R.den := by
    rw [Frac.eval, mul_assoc, Ring.inverse_mul_cancel _ hR, mul_one]
  rw [h P hP, h Q hQ]
  ring

namespace IsSeparatingFamily

variable {ξ : Z → ι → ℂ}

/-- Two regular functions on `D(H)` that agree at the `ξ z` are equal on `D(H)`. -/
lemma pointFn_ext (hξ : IsSeparatingFamily V ξ) (H : Form k ι) (P Q : Frac k ι)
    (hP : ∀ (T : TestRing k) (v : ι → T.A), V.IsPoint v → LandsIn v H → P.Den v)
    (hQ : ∀ (T : TestRing k) (v : ι → T.A), V.IsPoint v → LandsIn v H → Q.Den v)
    (h : ∀ z, LandsIn (ξ z) H → P.eval (ξ z) = Q.eval (ξ z))
    (T : TestRing k) (v : ι → T.A) (hv : V.IsPoint v) (hH : LandsIn v H) :
    P.eval v = Q.eval v := by
  let D : Form k ι := ⟨P.num * Q.den - Q.num * P.den, P.deg + Q.deg,
    (P.num_hom.mul Q.den_hom).sub (by rw [add_comm]; exact Q.num_hom.mul P.den_hom)⟩
  have hD {A : Type} [CommRing A] [Algebra k A] (w : ι → A) :
      D.eval w = aeval w P.num * aeval w Q.den - aeval w Q.num * aeval w P.den := by
    simp [D, Form.eval]
  have h0 : ∀ z, (D.mul H).eval (ξ z) = 0 := fun z ↦ by
    rw [Form.eval_mul]
    by_cases hz : H.eval (ξ z) = 0
    · rw [hz, mul_zero]
    have hu : LandsIn (ξ z) H := isUnit_iff_ne_zero.2 hz
    rw [hD, Frac.cross_sub (hP (.complex k) _ (hξ.1 z) hu) (hQ (.complex k) _ (hξ.1 z) hu),
      h z hu, sub_self, zero_mul, zero_mul]
  have h1 := hξ.2 (D.mul H) h0 T v hv
  rw [Form.eval_mul, hH.mul_left_eq_zero, hD,
    Frac.cross_sub (hP T v hv hH) (hQ T v hv hH)] at h1
  exact sub_eq_zero.1 ((IsUnit.mul (hP T v hv hH) (hQ T v hv hH)).mul_left_eq_zero.1 h1)

/-- Two morphisms that agree at the `ξ z` are the same: their 2×2 minors vanish. -/
lemma hom_ext (hξ : IsSeparatingFamily V ξ) (f g : Mor V W)
    (h : ∀ z c d, LandsIn (ξ z) (f.chart c) → LandsIn (ξ z) (g.chart d) →
      Proportional (f.app c (ξ z)) (g.app d (ξ z))) : f.Same g := by
  intro T v hv c d hc hd
  refine proportional_of_minors (f.maps T v hv c hc).2 (g.maps T v hv d hd).2 fun a b ↦ ?_
  have hf (j : ι') : (f.tup c j).poly.IsHomogeneous (f.deg c) := f.deg_tup c j ▸ (f.tup c j).isHom
  have hg (j : ι') : (g.tup d j).poly.IsHomogeneous (g.deg d) := g.deg_tup d j ▸ (g.tup d j).isHom
  let D : Form k ι := ⟨(f.tup c a).poly * (g.tup d b).poly - (f.tup c b).poly * (g.tup d a).poly,
    f.deg c + g.deg d, ((hf a).mul (hg b)).sub ((hf b).mul (hg a))⟩
  have hD {A : Type} [CommRing A] [Algebra k A] (w : ι → A) :
      D.eval w = f.app c w a * g.app d w b - f.app c w b * g.app d w a := by
    simp [D, Form.eval, Mor.app]
  have h0 : ∀ z, (D.mul ((f.chart c).mul (g.chart d))).eval (ξ z) = 0 := fun z ↦ by
    simp only [Form.eval_mul]
    by_cases hz : (f.chart c).eval (ξ z) = 0
    · rw [hz, zero_mul, mul_zero]
    by_cases hz' : (g.chart d).eval (ξ z) = 0
    · rw [hz', mul_zero, mul_zero]
    obtain ⟨u, _, e⟩ := h z c d (isUnit_iff_ne_zero.2 hz) (isUnit_iff_ne_zero.2 hz')
    have : D.eval (ξ z) = 0 := by rw [hD, e]; ring
    rw [this, zero_mul]
  have h1 := hξ.2 _ h0 T v hv
  simp only [Form.eval_mul] at h1
  rw [(IsUnit.mul hc hd).mul_left_eq_zero, hD, sub_eq_zero] at h1
  exact h1

/-- A morphism to projective space sending the `ξ z` into `G` sends all of `V` into `G`. -/
lemma exists_factor (hξ : IsSeparatingFamily V ξ) (Φ : Mor V (ProjSpace k κ)) (G : ProjVar k κ)
    (h : ∀ z c, LandsIn (ξ z) (Φ.chart c) → G.IsSol (Φ.app c (ξ z))) :
    ∃ d : Mor V G, ∃ e : d.κ = Φ.κ, ∀ (c : d.κ), d.chart c = Φ.chart (e ▸ c) ∧
      d.tup c = Φ.tup (e ▸ c) := by
  refine ⟨{ κ := Φ.κ, chart := Φ.chart, tup := Φ.tup, deg := Φ.deg, deg_tup := Φ.deg_tup
            cover := Φ.cover, maps := fun T v hv c hc ↦ ⟨fun q hq ↦ ?_, (Φ.maps T v hv c hc).2⟩
            glue := Φ.glue }, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
  have h0 : ∀ z, ((q.subst (Φ.tup c) (Φ.deg c) (Φ.deg_tup c)).mul (Φ.chart c)).eval (ξ z) = 0 :=
    fun z ↦ by
      rw [Form.eval_mul, Form.eval_subst]
      by_cases hz : (Φ.chart c).eval (ξ z) = 0
      · rw [hz, mul_zero]
      have : q.eval (fun j ↦ (Φ.tup c j).eval (ξ z)) = 0 := h z c (isUnit_iff_ne_zero.2 hz) q hq
      rw [this, zero_mul]
  have h1 := hξ.2 _ h0 T v hv
  rwa [Form.eval_mul, Form.eval_subst, hc.mul_left_eq_zero] at h1

/-- If a finite linear system on `V` gives the `ξ z` the coordinates `w z` of points of `G`, it is a
morphism `V → G` sending `ξ z` to `w z`. -/
lemma exists_map_of_coords [Fintype κ] [DecidableEq κ] (hξ : IsSeparatingFamily V ξ)
    {L : LineBundle V κ} (S : L.LinearSystem) (G : ProjVar k κ) (w : Z → κ → ℂ)
    (hw : ∀ z, G.IsPoint (w z))
    (hS : ∀ z, S.IsHomogeneousCoords (T := .complex k) (ξ z) (w z)) :
    ∃ d : Mor V G, (∀ z c, LandsIn (ξ z) (d.chart c) → Proportional (w z) (d.app c (ξ z))) ∧
      ((ProjSpace.hyperplaneBundle k κ).pull S.toMor).picClass = L.picClass := by
  have prop : ∀ z c, LandsIn (ξ z) (S.toMor.chart c) →
      Proportional (w z) (S.toMor.app c (ξ z)) := by
    intro z (c : κ) (hc : LandsIn (ξ z) (L.chart c))
    have hwc : IsUnit (w z c) := ((hS z).1 c).1 hc
    refine ⟨(∏ l, aeval (ξ z) (S.coord c l).den) * Ring.inverse (w z c),
      (S.isUnit_prod_den (T := .complex k) (hξ.1 z) hc).mul hwc.ringInverse, funext fun j ↦ ?_⟩
    change (S.tupForm c j).eval (ξ z) = _
    rw [S.eval_tupForm (T := .complex k) (hξ.1 z) hc, (hS z).2 c j hc]
    ring
  obtain ⟨d, e, hd⟩ := hξ.exists_factor S.toMor G fun z c hc ↦
    ((hw z).of_proportional (prop z c hc)).1
  refine ⟨d, fun z c hc ↦ ?_, S.picClass_pull_toMor⟩
  have h := prop z (e ▸ c) ((hd c).1 ▸ hc)
  unfold Mor.app at h ⊢
  rw [(hd c).2]
  exact h

end IsSeparatingFamily

/-- A morphism of zero sets whose image contains a dense family is surjective on points with values
in algebraically closed fields. -/
lemma IsDenseFamily.surjective [Finite ι] [Finite ι'] {ξ : Z → ι → ℂ} (hξ : IsDenseFamily V ξ)
    (f : Mor W V) (y : Z → ι' → ℂ) (hy : ∀ z, W.IsPoint (y z))
    (h_lift : ∀ z c, LandsIn (y z) (f.chart c) → Proportional (ξ z) (f.app c (y z)))
    (K : Type) [Field K] [IsAlgClosed K] [Algebra k K] (v : ι → K) (hv : V.IsSol v)
    (hv0 : ∃ i, v i ≠ 0) :
    ∃ (w : ι' → K) (c : f.κ), W.IsPoint w ∧ LandsIn w (f.chart c) ∧ Proportional v (f.app c w) := by
  sorry -- main theorem of elimination theory: the image is cut out by forms, which kill all `ξ z`

/-- A dense finite family of complex points reaches every point `s` of `V` along an arc: a vector
with entries in a rank one valuation ring of `ℂ`, proportional to some `η i`, whose reduction has
the same vanishing forms as `s`. -/
lemma exists_valuative_arc_of_isDenseFamily [IsNoetherianRing k] [Finite ι] [Finite Z]
    (η : Z → ι → ℂ) (hη : IsDenseFamily V η) {K : Type} [Field K] [Algebra k K] (s : ι → K)
    (hs : V.IsSol s) (hs0 : ∃ j, s j ≠ 0) :
    ∃ (i : Z) (v : Valuation ℂ NNReal) (a : ι → ℂ), Proportional (η i) a ∧ (∀ j, v (a j) ≤ 1) ∧
      (∃ j, v (a j) = 1) ∧ (∀ c : k, v (algebraMap k ℂ c) ≤ 1) ∧
      ∀ F : Form k ι, v (F.eval a) < 1 ↔ F.eval s = 0 := by
  sorry -- take `η i` specialising to `s`; a rank one valuation ring of ℂ dominating that local ring

end New

end
