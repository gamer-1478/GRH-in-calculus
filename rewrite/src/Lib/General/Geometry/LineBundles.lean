import Lib.Base
import Mathlib

/-!
# Line bundles on projective zero sets: cocycles of ratios of forms

Model. A variety over a ring `k` is the zero set in projective space of finitely many forms
(homogeneous polynomials). A point with values in a local `k`-algebra `A` is a vector in `A^ι`
satisfying the forms with one coordinate a unit, up to a unit factor. A morphism is, chart by chart,
a vector of forms of one degree. An open set `D(h)` is where the form `h` is a unit. A line bundle is
a cocycle `g_ij` of ratios of forms of equal degree on charts `D(h_i)`; its class is taken modulo
rescaling on a refinement of the charts.
-/

noncomputable section

open MvPolynomial

namespace New

variable {k : Type} [CommRing k] {ι ι' ι'' : Type}

/-! ## Forms -/

/-- A homogeneous polynomial together with its degree. -/
structure Form (k : Type) [CommRing k] (ι : Type) where
  poly : MvPolynomial ι k
  deg : ℕ
  isHom : poly.IsHomogeneous deg

/-- Scaling the argument of a form of degree `d` by `c` multiplies the value by `c ^ d`. -/
lemma aeval_smul_of_isHomogeneous {A : Type*} [CommRing A] [Algebra k A] {p : MvPolynomial ι k}
    {d : ℕ} (hp : p.IsHomogeneous d) (c : A) (v : ι → A) :
    aeval (fun i ↦ c * v i) p = c ^ d * aeval v p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hp (mem_support_iff.1 hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

/-- A ring map commutes with the inverse of a unit. -/
lemma map_ringInverse_of_isUnit {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {x : A}
    (hx : IsUnit x) : φ (Ring.inverse x) = Ring.inverse (φ x) := by
  obtain ⟨u, rfl⟩ := hx
  have h : φ (u : A) = ((Units.map (φ : A →* B) u : Bˣ) : B) := rfl
  rw [Ring.inverse_unit, h, Ring.inverse_unit]
  rfl

namespace Form

variable {A : Type*} [CommRing A] [Algebra k A]

/-- The value of a form at a vector. -/
def eval (F : Form k ι) (v : ι → A) : A := aeval v F.poly

def one : Form k ι := ⟨1, 0, isHomogeneous_one ι k⟩

def var (i : ι) : Form k ι := ⟨X i, 1, isHomogeneous_X k i⟩

def mul (F G : Form k ι) : Form k ι := ⟨F.poly * G.poly, F.deg + G.deg, F.isHom.mul G.isHom⟩

def prod {Λ : Type*} (s : Finset Λ) (F : Λ → Form k ι) : Form k ι :=
  ⟨∏ a ∈ s, (F a).poly, ∑ a ∈ s, (F a).deg, IsHomogeneous.prod _ _ _ fun a _ ↦ (F a).isHom⟩

@[simp] lemma eval_one (v : ι → A) : (one : Form k ι).eval v = 1 := by simp [eval, one]
@[simp] lemma eval_var (i : ι) (v : ι → A) : (var i : Form k ι).eval v = v i := by simp [eval, var]
@[simp] lemma eval_mul (F G : Form k ι) (v : ι → A) : (F.mul G).eval v = F.eval v * G.eval v := by
  simp [eval, mul]
@[simp] lemma eval_prod {Λ : Type*} (s : Finset Λ) (F : Λ → Form k ι) (v : ι → A) :
    (prod s F).eval v = ∏ a ∈ s, (F a).eval v := by simp [eval, prod]

lemma eval_smul (F : Form k ι) (c : A) (v : ι → A) :
    F.eval (fun i ↦ c * v i) = c ^ F.deg * F.eval v := aeval_smul_of_isHomogeneous F.isHom c v

lemma eval_map {B : Type*} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (F : Form k ι) (v : ι → A) :
    F.eval (fun i ↦ φ (v i)) = φ (F.eval v) :=
  (DFunLike.congr_fun (comp_aeval v φ) F.poly).symm

/-- Substitution of forms of one degree `d` into a form. -/
def subst (F : Form k ι') (t : ι' → Form k ι) (d : ℕ) (h : ∀ j, (t j).deg = d) : Form k ι :=
  ⟨aeval (fun j ↦ (t j).poly) F.poly, d * F.deg, by
    rw [aeval_def]
    exact F.isHom.eval₂ _ _ (fun r ↦ isHomogeneous_C _ r) fun j ↦ h j ▸ (t j).isHom⟩

@[simp] lemma eval_subst (F : Form k ι') (t : ι' → Form k ι) (d : ℕ) (h : ∀ j, (t j).deg = d)
    (v : ι → A) : (F.subst t d h).eval v = F.eval fun j ↦ (t j).eval v :=
  DFunLike.congr_fun (comp_aeval (fun j ↦ (t j).poly) (aeval (R := k) v)) F.poly

end Form

/-! ## Proportional vectors -/

section Proportional

variable {A : Type*} [CommRing A]

/-- `w` is a unit multiple of `v`. -/
def Proportional (v w : ι → A) : Prop := ∃ u : A, IsUnit u ∧ w = fun i ↦ u * v i

lemma Proportional.refl (v : ι → A) : Proportional v v := ⟨1, isUnit_one, by simp⟩

lemma Proportional.symm {v w : ι → A} (h : Proportional v w) : Proportional w v := by
  obtain ⟨u, ⟨u, rfl⟩, rfl⟩ := h
  exact ⟨(u⁻¹ : Aˣ), Units.isUnit _, by simp⟩

lemma Proportional.trans {v w z : ι → A} (h : Proportional v w) (h' : Proportional w z) :
    Proportional v z := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨u', hu', rfl⟩ := h'
  exact ⟨u' * u, hu'.mul hu, by simp [mul_assoc]⟩

/-- Over a local ring, two vectors with a unit entry and all 2×2 minors zero are proportional. -/
lemma proportional_of_minors [IsLocalRing A] {v w : ι → A} (hv : ∃ i, IsUnit (v i))
    (hw : ∃ i, IsUnit (w i)) (h : ∀ a b, v a * w b = v b * w a) : Proportional v w := by
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hj⟩ := hw
  have hwi : IsUnit (w i) := by
    have : IsUnit (v j * w i) := h i j ▸ hi.mul hj
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨a, ha⟩ := hi
  refine ⟨w i * (a⁻¹ : Aˣ), hwi.mul (Units.isUnit _), funext fun b ↦ ?_⟩
  have hb : (a : A) * w b = v b * w i := by rw [ha]; exact h i b
  calc w b = (a⁻¹ : Aˣ) * ((a : A) * w b) := by rw [Units.inv_mul_cancel_left]
    _ = w i * (a⁻¹ : Aˣ) * v b := by rw [hb]; ring

lemma Form.isUnit_eval_iff_of_proportional [Algebra k A] (F : Form k ι) {v w : ι → A}
    (h : Proportional v w) : IsUnit (F.eval w) ↔ IsUnit (F.eval v) := by
  obtain ⟨u, hu, rfl⟩ := h
  rw [F.eval_smul, IsUnit.mul_iff]
  simp [hu.pow]

end Proportional

/-! ## Ratios of forms -/

/-- A ratio of two forms of the same degree. -/
structure Frac (k : Type) [CommRing k] (ι : Type) where
  num : MvPolynomial ι k
  den : MvPolynomial ι k
  deg : ℕ
  num_hom : num.IsHomogeneous deg
  den_hom : den.IsHomogeneous deg

namespace Frac

variable {A : Type*} [CommRing A] [Algebra k A]

/-- The denominator is a unit at `v`. -/
def Den (F : Frac k ι) (v : ι → A) : Prop := IsUnit (aeval v F.den)

def eval (F : Frac k ι) (v : ι → A) : A := aeval v F.num * Ring.inverse (aeval v F.den)

def one : Frac k ι := ⟨1, 1, 0, isHomogeneous_one ι k, isHomogeneous_one ι k⟩

def mul (F G : Frac k ι) : Frac k ι :=
  ⟨F.num * G.num, F.den * G.den, F.deg + G.deg, F.num_hom.mul G.num_hom, F.den_hom.mul G.den_hom⟩

def inv (F : Frac k ι) : Frac k ι := ⟨F.den, F.num, F.deg, F.den_hom, F.num_hom⟩

def add (F G : Frac k ι) : Frac k ι :=
  ⟨F.num * G.den + G.num * F.den, F.den * G.den, F.deg + G.deg,
    (F.num_hom.mul G.den_hom).add (by rw [add_comm]; exact G.num_hom.mul F.den_hom),
    F.den_hom.mul G.den_hom⟩

def smul (c : k) (F : Frac k ι) : Frac k ι :=
  ⟨C c * F.num, F.den, F.deg, by simpa using (isHomogeneous_C ι c).mul F.num_hom, F.den_hom⟩

def prod {Λ : Type*} (s : Finset Λ) (F : Λ → Frac k ι) : Frac k ι :=
  ⟨∏ a ∈ s, (F a).num, ∏ a ∈ s, (F a).den, ∑ a ∈ s, (F a).deg,
    IsHomogeneous.prod _ _ _ fun a _ ↦ (F a).num_hom,
    IsHomogeneous.prod _ _ _ fun a _ ↦ (F a).den_hom⟩

/-- Substitution of forms of one degree into a ratio. -/
def subst (F : Frac k ι') (t : ι' → Form k ι) (d : ℕ) (h : ∀ j, (t j).deg = d) : Frac k ι :=
  let n : Form k ι := (⟨F.num, F.deg, F.num_hom⟩ : Form k ι').subst t d h
  let m : Form k ι := (⟨F.den, F.deg, F.den_hom⟩ : Form k ι').subst t d h
  ⟨n.poly, m.poly, d * F.deg, n.isHom, m.isHom⟩

lemma eval_subst (F : Frac k ι') (t : ι' → Form k ι) (d : ℕ) (h : ∀ j, (t j).deg = d)
    (v : ι → A) : (F.subst t d h).eval v = F.eval fun j ↦ (t j).eval v := by
  have H (p : MvPolynomial ι' k) :
      aeval v (aeval (fun j ↦ (t j).poly) p) = aeval (fun j ↦ (t j).eval v) p :=
    DFunLike.congr_fun (comp_aeval (fun j ↦ (t j).poly) (aeval (R := k) v)) p
  simp only [eval, subst, Form.subst, H]

lemma den_subst (F : Frac k ι') (t : ι' → Form k ι) (d : ℕ) (h : ∀ j, (t j).deg = d)
    (v : ι → A) : (F.subst t d h).Den v ↔ F.Den fun j ↦ (t j).eval v := by
  have H : aeval v (aeval (fun j ↦ (t j).poly) F.den) = aeval (fun j ↦ (t j).eval v) F.den :=
    DFunLike.congr_fun (comp_aeval (fun j ↦ (t j).poly) (aeval (R := k) v)) F.den
  simp only [Den, subst, Form.subst, H]

@[simp] lemma eval_one (v : ι → A) : (one : Frac k ι).eval v = 1 := by simp [eval, one]
@[simp] lemma den_one (v : ι → A) : (one : Frac k ι).Den v := by simp [Den, one]

@[simp] lemma eval_mul (F G : Frac k ι) (v : ι → A) : (F.mul G).eval v = F.eval v * G.eval v := by
  simp only [eval, mul, map_mul, Ring.mul_inverse_rev]
  ring

lemma den_mul {F G : Frac k ι} {v : ι → A} (hF : F.Den v) (hG : G.Den v) : (F.mul G).Den v := by
  simp only [Den, mul, map_mul]
  exact IsUnit.mul hF hG

lemma den_add {F G : Frac k ι} {v : ι → A} (hF : F.Den v) (hG : G.Den v) : (F.add G).Den v := by
  simp only [Den, add, map_mul]
  exact IsUnit.mul hF hG

lemma eval_add {F G : Frac k ι} {v : ι → A} (hF : F.Den v) (hG : G.Den v) :
    (F.add G).eval v = F.eval v + G.eval v := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  simp only [eval, add, map_add, map_mul, ← ha, ← hb]
  rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv,
    Units.val_mul]
  have h1 : (a : A) * (a⁻¹ : Aˣ) = 1 := a.mul_inv
  have h2 : (b : A) * (b⁻¹ : Aˣ) = 1 := b.mul_inv
  linear_combination (aeval v F.num * (a⁻¹ : Aˣ)) * h2 + (aeval v G.num * (b⁻¹ : Aˣ)) * h1

lemma eval_smul (c : k) (F : Frac k ι) (v : ι → A) :
    (F.smul c).eval v = algebraMap k A c * F.eval v := by
  simp only [eval, smul, map_mul, aeval_C, mul_assoc]

lemma den_of_isUnit_num_eval {F : Frac k ι} {v : ι → A} (hF : F.Den v) (h : IsUnit (F.eval v)) :
    F.inv.Den v := by
  have : aeval v F.num = F.eval v * aeval v F.den := by
    rw [eval, mul_assoc, Ring.inverse_mul_cancel _ hF, mul_one]
  change IsUnit (aeval v F.num)
  rw [this]
  exact h.mul hF

lemma eval_mul_eval_inv {F : Frac k ι} {v : ι → A} (hF : F.Den v) (h : IsUnit (F.eval v)) :
    F.eval v * F.inv.eval v = 1 := by
  have hn : IsUnit (aeval v F.num) := den_of_isUnit_num_eval hF h
  change aeval v F.num * Ring.inverse (aeval v F.den) *
    (aeval v F.den * Ring.inverse (aeval v F.num)) = 1
  rw [mul_assoc, ← mul_assoc (Ring.inverse _), Ring.inverse_mul_cancel _ hF, one_mul,
    Ring.mul_inverse_cancel _ hn]

/-- A ratio of forms of equal degree does not change when the vector is rescaled by a unit. -/
lemma eval_of_proportional (F : Frac k ι) {v w : ι → A} (h : Proportional v w) :
    F.eval w = F.eval v := by
  obtain ⟨u, hu, rfl⟩ := h
  simp only [eval, aeval_smul_of_isHomogeneous F.num_hom, aeval_smul_of_isHomogeneous F.den_hom,
    Ring.mul_inverse_rev]
  calc u ^ F.deg * aeval v F.num * (Ring.inverse (aeval v F.den) * Ring.inverse (u ^ F.deg))
      = (u ^ F.deg * Ring.inverse (u ^ F.deg)) *
          (aeval v F.num * Ring.inverse (aeval v F.den)) := by ring
    _ = _ := by rw [Ring.mul_inverse_cancel _ (hu.pow _), one_mul]

lemma den_of_proportional {F : Frac k ι} {v w : ι → A} (h : Proportional v w) (hF : F.Den v) :
    F.Den w :=
  ((⟨F.den, F.deg, F.den_hom⟩ : Form k ι).isUnit_eval_iff_of_proportional h).2 hF

lemma eval_map {B : Type*} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (F : Frac k ι) {v : ι → A}
    (hF : F.Den v) : F.eval (fun i ↦ φ (v i)) = φ (F.eval v) := by
  have H (p : MvPolynomial ι k) : aeval (fun i ↦ φ (v i)) p = φ (aeval v p) :=
    (DFunLike.congr_fun (comp_aeval v φ) p).symm
  have hi : φ (Ring.inverse (aeval v F.den)) = Ring.inverse (φ (aeval v F.den)) :=
    map_ringInverse_of_isUnit φ.toRingHom hF
  simp only [eval, H, map_mul, hi]

end Frac

/-! ## Varieties, points, test rings -/

/-- A projective zero set: finitely many forms in the variables `ι`. -/
structure ProjVar (k : Type) [CommRing k] (ι : Type) where
  eqns : Finset (Form k ι)

namespace ProjVar

/-- Projective space itself. -/
def space (k : Type) [CommRing k] (ι : Type) : ProjVar k ι := ⟨∅⟩

variable (X : ProjVar k ι) {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

def IsSol (v : ι → A) : Prop := ∀ q ∈ X.eqns, q.eval v = 0

/-- A point: a solution with one coordinate a unit (the right notion over a local ring). -/
def IsPoint (v : ι → A) : Prop := X.IsSol v ∧ ∃ i, IsUnit (v i)

variable {X}

lemma IsPoint.map {v : ι → A} (h : X.IsPoint v) (φ : A →ₐ[k] B) : X.IsPoint fun i ↦ φ (v i) := by
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · rw [q.eval_map, h.1 q hq, map_zero]
  · obtain ⟨i, hi⟩ := h.2
    exact ⟨i, hi.map φ⟩

lemma IsPoint.of_proportional {v w : ι → A} (h : X.IsPoint v) (p : Proportional v w) :
    X.IsPoint w := by
  obtain ⟨u, hu, rfl⟩ := p
  refine ⟨fun q hq ↦ ?_, ?_⟩
  · rw [q.eval_smul, h.1 q hq, mul_zero]
  · obtain ⟨i, hi⟩ := h.2
    exact ⟨i, hu.mul hi⟩

end ProjVar

/-- A local `k`-algebra, the ring in which a point takes its values. -/
structure TestRing (k : Type) [CommRing k] where
  A : Type
  [commRing : CommRing A]
  [isLocal : IsLocalRing A]
  [algebra : Algebra k A]

attribute [instance] TestRing.commRing TestRing.isLocal TestRing.algebra

/-- The vector `v` lands in the open set `D(H)`. -/
def LandsIn {A : Type*} [CommRing A] [Algebra k A] (v : ι → A) (H : Form k ι) : Prop :=
  IsUnit (H.eval v)

/-- A function on points: a value in `A` for every `A`-valued vector. -/
abbrev PointFn (k : Type) [CommRing k] (ι : Type) := (T : TestRing k) → (ι → T.A) → T.A

/-! ## Morphisms -/

/-- A morphism: on each chart `D(chart c)` a vector `tup c` of forms of degree `deg c`, agreeing on
overlaps up to a unit. -/
structure Mor (X : ProjVar k ι) (Y : ProjVar k ι') where
  κ : Type
  chart : κ → Form k ι
  tup : κ → ι' → Form k ι
  deg : κ → ℕ
  deg_tup : ∀ c j, (tup c j).deg = deg c
  cover : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∃ c, LandsIn v (chart c)
  maps : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ c, LandsIn v (chart c) →
    Y.IsPoint fun j ↦ (tup c j).eval v
  glue : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ c d, LandsIn v (chart c) →
    LandsIn v (chart d) → Proportional (fun j ↦ (tup c j).eval v) (fun j ↦ (tup d j).eval v)

namespace Mor

variable {X : ProjVar k ι} {Y : ProjVar k ι'} {Z : ProjVar k ι''}

/-- The image of the point `v` computed on the chart `c`. -/
def app (f : Mor X Y) (c : f.κ) {A : Type*} [CommRing A] [Algebra k A] (v : ι → A) : ι' → A :=
  fun j ↦ (f.tup c j).eval v

/-- Two morphisms give the same map on points. -/
def Same (f g : Mor X Y) : Prop :=
  ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ c d, LandsIn v (f.chart c) →
    LandsIn v (g.chart d) → Proportional (f.app c v) (g.app d v)

def id (X : ProjVar k ι) : Mor X X where
  κ := ι
  chart := Form.var
  tup _ := Form.var
  deg _ := 1
  deg_tup _ _ := rfl
  cover _ v h := by simpa [LandsIn] using h.2
  maps _ v h _ _ := by simpa using h
  glue _ v _ _ _ _ _ := Proportional.refl _

def comp (f : Mor X Y) (g : Mor Y Z) : Mor X Z where
  κ := f.κ × g.κ
  chart p := (f.chart p.1).mul ((g.chart p.2).subst (f.tup p.1) (f.deg p.1) (f.deg_tup p.1))
  tup p j := (g.tup p.2 j).subst (f.tup p.1) (f.deg p.1) (f.deg_tup p.1)
  deg p := f.deg p.1 * g.deg p.2
  deg_tup p j := by simp [Form.subst, g.deg_tup]
  cover T v hv := by
    obtain ⟨c, hc⟩ := f.cover T v hv
    obtain ⟨d, hd⟩ := g.cover T _ (f.maps T v hv c hc)
    refine ⟨(c, d), ?_⟩
    simp only [LandsIn, Form.eval_mul, Form.eval_subst] at hd ⊢
    exact IsUnit.mul hc hd
  maps T v hv p hp := by
    simp only [LandsIn, Form.eval_mul, Form.eval_subst, IsUnit.mul_iff] at hp
    simpa only [Form.eval_subst] using g.maps T _ (f.maps T v hv _ hp.1) _ hp.2
  glue T v hv p q hp hq := by
    simp only [LandsIn, Form.eval_mul, Form.eval_subst, IsUnit.mul_iff] at hp hq
    have h := f.glue T v hv _ _ hp.1 hq.1
    have hq2 : LandsIn (fun j ↦ (f.tup p.1 j).eval v) (g.chart q.2) :=
      ((g.chart q.2).isUnit_eval_iff_of_proportional h).1 hq.2
    simp only [Form.eval_subst]
    refine (g.glue T _ (f.maps T v hv _ hp.1) _ _ hp.2 hq2).trans ?_
    obtain ⟨u, hu, e⟩ := h
    refine ⟨u ^ g.deg q.2, hu.pow _, funext fun j ↦ ?_⟩
    simp only [Form.eval_subst, e, Form.eval_smul, g.deg_tup]

end Mor

/-! ## Line bundles -/

/-- A line bundle: charts `D(chart i)` covering `X` and an invertible cocycle of ratios of forms. -/
structure LineBundle (X : ProjVar k ι) (κ : Type) where
  chart : κ → Form k ι
  transition : κ → κ → Frac k ι
  cover : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∃ i, LandsIn v (chart i)
  regular : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ i j, LandsIn v (chart i) →
    LandsIn v (chart j) → (transition i j).Den v
  transition_self : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ i, LandsIn v (chart i) →
    (transition i i).eval v = 1
  transition_trans : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ i j l,
    LandsIn v (chart i) → LandsIn v (chart j) → LandsIn v (chart l) →
    (transition i j).eval v * (transition j l).eval v = (transition i l).eval v

namespace LineBundle

variable {X : ProjVar k ι} {Y : ProjVar k ι'} {κ μ ν : Type}
  (L : LineBundle X κ) (M : LineBundle X μ)

lemma transition_mul_transition {T : TestRing k} {v : ι → T.A} (hv : X.IsPoint v) {i j : κ}
    (hi : LandsIn v (L.chart i)) (hj : LandsIn v (L.chart j)) :
    (L.transition i j).eval v * (L.transition j i).eval v = 1 := by
  rw [L.transition_trans T v hv i j i hi hj hi, L.transition_self T v hv i hi]

lemma isUnit_transition {T : TestRing k} {v : ι → T.A} (hv : X.IsPoint v) {i j : κ}
    (hi : LandsIn v (L.chart i)) (hj : LandsIn v (L.chart j)) :
    IsUnit ((L.transition i j).eval v) :=
  .of_mul_eq_one _ (L.transition_mul_transition hv hi hj)

def one (X : ProjVar k ι) : LineBundle X Unit where
  chart _ := Form.one
  transition _ _ := Frac.one
  cover T v _ := ⟨(), by simp [LandsIn]⟩
  regular := by intros; simp
  transition_self := by intros; simp
  transition_trans := by intros; simp

def inv : LineBundle X κ where
  chart := L.chart
  transition i j := L.transition j i
  cover := L.cover
  regular T v hv i j hi hj := L.regular T v hv j i hj hi
  transition_self := L.transition_self
  transition_trans T v hv i j l hi hj hl := by
    rw [mul_comm]; exact L.transition_trans T v hv l j i hl hj hi

def mul : LineBundle X (κ × μ) where
  chart p := (L.chart p.1).mul (M.chart p.2)
  transition p q := (L.transition p.1 q.1).mul (M.transition p.2 q.2)
  cover T v hv := by
    obtain ⟨i, hi⟩ := L.cover T v hv
    obtain ⟨a, ha⟩ := M.cover T v hv
    exact ⟨(i, a), by simp only [LandsIn, Form.eval_mul]; exact IsUnit.mul hi ha⟩
  regular T v hv p q hp hq := by
    simp only [LandsIn, Form.eval_mul, IsUnit.mul_iff] at hp hq
    exact Frac.den_mul (L.regular T v hv _ _ hp.1 hq.1) (M.regular T v hv _ _ hp.2 hq.2)
  transition_self T v hv p hp := by
    simp only [LandsIn, Form.eval_mul, IsUnit.mul_iff] at hp
    simp [L.transition_self T v hv _ hp.1, M.transition_self T v hv _ hp.2]
  transition_trans T v hv p q r hp hq hr := by
    simp only [LandsIn, Form.eval_mul, IsUnit.mul_iff] at hp hq hr
    simp only [Frac.eval_mul]
    rw [← L.transition_trans T v hv _ _ _ hp.1 hq.1 hr.1,
      ← M.transition_trans T v hv _ _ _ hp.2 hq.2 hr.2]
    ring

/-- Pull-back: substitute the tuple of the morphism into the cocycle. -/
def pull (f : Mor Y X) : LineBundle Y (κ × f.κ) where
  chart p := (f.chart p.2).mul ((L.chart p.1).subst (f.tup p.2) (f.deg p.2) (f.deg_tup p.2))
  transition p q := (L.transition p.1 q.1).subst (f.tup p.2) (f.deg p.2) (f.deg_tup p.2)
  cover T v hv := by
    obtain ⟨c, hc⟩ := f.cover T v hv
    obtain ⟨i, hi⟩ := L.cover T _ (f.maps T v hv c hc)
    refine ⟨(i, c), ?_⟩
    simp only [LandsIn, Form.eval_mul, Form.eval_subst] at hi ⊢
    exact IsUnit.mul hc hi
  regular T v hv p q hp hq := by
    simp only [LandsIn, Form.eval_mul, Form.eval_subst, IsUnit.mul_iff] at hp hq
    rw [Frac.den_subst]
    exact L.regular T _ (f.maps T v hv _ hp.1) _ _ hp.2
      (((L.chart q.1).isUnit_eval_iff_of_proportional (f.glue T v hv _ _ hp.1 hq.1)).1 hq.2)
  transition_self T v hv p hp := by
    simp only [LandsIn, Form.eval_mul, Form.eval_subst, IsUnit.mul_iff] at hp
    rw [Frac.eval_subst]
    exact L.transition_self T _ (f.maps T v hv _ hp.1) _ hp.2
  transition_trans T v hv p q r hp hq hr := by
    simp only [LandsIn, Form.eval_mul, Form.eval_subst, IsUnit.mul_iff] at hp hq hr
    simp only [Frac.eval_subst]
    have h := f.glue T v hv _ _ hp.1 hq.1
    rw [(L.transition q.1 r.1).eval_of_proportional h]
    exact L.transition_trans T _ (f.maps T v hv _ hp.1) _ _ _ hp.2
      (((L.chart q.1).isUnit_eval_iff_of_proportional h).1 hq.2)
      (((L.chart r.1).isUnit_eval_iff_of_proportional (f.glue T v hv _ _ hp.1 hr.1)).1 hr.2)

/-! ### Sections -/

/-- A global section: `s_i` regular on chart `i` and `s_i = g_ij s_j` on overlaps. -/
def IsSection (s : κ → Frac k ι) : Prop :=
  (∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ i, LandsIn v (L.chart i) → (s i).Den v) ∧
  ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ i j, LandsIn v (L.chart i) →
    LandsIn v (L.chart j) → (s i).eval v = (L.transition i j).eval v * (s j).eval v

/-- A nowhere vanishing section. -/
def IsFrame (s : κ → Frac k ι) : Prop :=
  L.IsSection s ∧ ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ i, LandsIn v (L.chart i) →
    IsUnit ((s i).eval v)

lemma IsSection.add {s t : κ → Frac k ι} (hs : L.IsSection s) (ht : L.IsSection t) :
    L.IsSection fun i ↦ (s i).add (t i) := by
  refine ⟨fun T v hv i hi ↦ Frac.den_add (hs.1 T v hv i hi) (ht.1 T v hv i hi),
    fun T v hv i j hi hj ↦ ?_⟩
  rw [Frac.eval_add (hs.1 T v hv i hi) (ht.1 T v hv i hi),
    Frac.eval_add (hs.1 T v hv j hj) (ht.1 T v hv j hj), hs.2 T v hv i j hi hj,
    ht.2 T v hv i j hi hj, mul_add]

lemma IsSection.smul {s : κ → Frac k ι} (hs : L.IsSection s) (c : k) :
    L.IsSection fun i ↦ (s i).smul c := by
  refine ⟨hs.1, fun T v hv i j hi hj ↦ ?_⟩
  simp only [Frac.eval_smul, hs.2 T v hv i j hi hj]
  ring

open scoped Classical in
/-- The values of a family of ratios on the charts, extended by zero. -/
def values (s : κ → Frac k ι) : κ → PointFn k ι :=
  fun i T v ↦ if X.IsPoint v ∧ LandsIn v (L.chart i) then (s i).eval v else 0

/-- The `k`-module of global sections, as families of functions on points. -/
def H0 : Submodule k (κ → PointFn k ι) where
  carrier := {f | ∃ s, L.IsSection s ∧ f = L.values s}
  zero_mem' := by
    refine ⟨fun _ ↦ Frac.smul 0 Frac.one, ⟨fun _ _ _ _ _ ↦ by simp [Frac.Den, Frac.smul, Frac.one],
      fun _ _ _ _ _ _ _ ↦ by simp [Frac.eval_smul]⟩, ?_⟩
    funext i T v
    simp [values, Frac.eval_smul]
  add_mem' := by
    rintro f g ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    refine ⟨_, hs.add L ht, ?_⟩
    funext i T v
    simp only [values, Pi.add_apply]
    split_ifs with h
    · rw [Frac.eval_add (hs.1 T v h.1 i h.2) (ht.1 T v h.1 i h.2)]
    · simp
  smul_mem' := by
    rintro c f ⟨s, hs, rfl⟩
    refine ⟨_, hs.smul L c, ?_⟩
    funext i T v
    simp only [values, Pi.smul_apply, Algebra.smul_def]
    split_ifs with h
    · rw [Frac.eval_smul]
    · simp

/-- Sections are determined by their values at the points of each chart. -/
lemma H0_ext {r s : L.H0}
    (h : ∀ (i : κ) (T : TestRing k) (v : ι → T.A), X.IsPoint v → LandsIn v (L.chart i) →
      r.1 i T v = s.1 i T v) : r = s := by
  obtain ⟨_, a, _, rfl⟩ := r
  obtain ⟨_, b, _, rfl⟩ := s
  refine Subtype.ext (funext fun i ↦ funext fun T ↦ funext fun v ↦ ?_)
  by_cases hv : X.IsPoint v ∧ LandsIn v (L.chart i)
  · exact h i T v hv.1 hv.2
  · simp [values, hv]

/-! ### Isomorphism of cocycles -/

/-- An isomorphism `L ≅ M`: a refinement `D(r c)` of both covers and units `u_c` with
`u_c · m = g · u_d`. -/
structure Iso (L : LineBundle X κ) (M : LineBundle X μ) where
  ρ : Type
  r : ρ → Form k ι
  e : ρ → κ
  f : ρ → μ
  u : ρ → Frac k ι
  cover : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∃ c, LandsIn v (r c)
  le : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ c, LandsIn v (r c) →
    LandsIn v (L.chart (e c)) ∧ LandsIn v (M.chart (f c))
  unit : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ c, LandsIn v (r c) →
    (u c).Den v ∧ IsUnit ((u c).eval v)
  compat : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ c d, LandsIn v (r c) →
    LandsIn v (r d) →
    (u c).eval v * (M.transition (f c) (f d)).eval v =
      (L.transition (e c) (e d)).eval v * (u d).eval v

def IsIsomorphic (L : LineBundle X κ) (M : LineBundle X μ) : Prop := Nonempty (Iso L M)

/-- A cocycle obtained from `L` by refining the cover is isomorphic to `L`. -/
lemma isIsomorphic_of_refine (L : LineBundle X κ) (M : LineBundle X μ) (e : μ → κ)
    (hc : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ a, LandsIn v (M.chart a) →
      LandsIn v (L.chart (e a)))
    (hg : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ a b, LandsIn v (M.chart a) →
      LandsIn v (M.chart b) → (M.transition a b).eval v = (L.transition (e a) (e b)).eval v) :
    IsIsomorphic M L :=
  ⟨{ ρ := μ, r := M.chart, e := _root_.id, f := e, u := fun _ ↦ Frac.one, cover := M.cover
     le := fun T v hv c h ↦ ⟨h, hc T v hv c h⟩
     unit := fun _ _ _ _ _ ↦ by simp
     compat := fun T v hv c d h h' ↦ by simp [hg T v hv c d h h'] }⟩

lemma IsIsomorphic.refl : IsIsomorphic L L :=
  isIsomorphic_of_refine L L _root_.id (fun _ _ _ _ h ↦ h) fun _ _ _ _ _ _ _ ↦ rfl

lemma IsIsomorphic.symm {L : LineBundle X κ} {M : LineBundle X μ} :
    IsIsomorphic L M → IsIsomorphic M L := by
  rintro ⟨I⟩
  refine ⟨{ ρ := I.ρ, r := I.r, e := I.f, f := I.e, u := fun c ↦ (I.u c).inv, cover := I.cover
            le := fun T v hv c h ↦ (I.le T v hv c h).symm
            unit := ?_, compat := ?_ }⟩
  · intro T v hv c h
    obtain ⟨hd, hu⟩ := I.unit T v hv c h
    exact ⟨Frac.den_of_isUnit_num_eval hd hu,
      .of_mul_eq_one _ ((mul_comm _ _).trans (Frac.eval_mul_eval_inv hd hu))⟩
  · intro T v hv c d hc hd
    have h := I.compat T v hv c d hc hd
    have h1 := Frac.eval_mul_eval_inv (I.unit T v hv c hc).1 (I.unit T v hv c hc).2
    have h2 := Frac.eval_mul_eval_inv (I.unit T v hv d hd).1 (I.unit T v hv d hd).2
    linear_combination (-((I.u c).inv.eval v * (I.u d).inv.eval v)) * h
      + ((M.transition (I.f c) (I.f d)).eval v * (I.u d).inv.eval v) * h1
      - ((L.transition (I.e c) (I.e d)).eval v * (I.u c).inv.eval v) * h2

lemma IsIsomorphic.trans {L : LineBundle X κ} {M : LineBundle X μ} {N : LineBundle X ν} :
    IsIsomorphic L M → IsIsomorphic M N → IsIsomorphic L N := by
  rintro ⟨I⟩ ⟨J⟩
  have key : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ p : I.ρ × J.ρ,
      LandsIn v ((I.r p.1).mul (J.r p.2)) → LandsIn v (I.r p.1) ∧ LandsIn v (J.r p.2) := by
    intro T v _ p h
    simpa only [LandsIn, Form.eval_mul, IsUnit.mul_iff] using h
  refine ⟨{ ρ := I.ρ × J.ρ, r := fun p ↦ (I.r p.1).mul (J.r p.2), e := fun p ↦ I.e p.1
            f := fun p ↦ J.f p.2
            u := fun p ↦ ((I.u p.1).mul (M.transition (I.f p.1) (J.e p.2))).mul (J.u p.2)
            cover := ?_, le := ?_, unit := ?_, compat := ?_ }⟩
  · intro T v hv
    obtain ⟨c, hc⟩ := I.cover T v hv
    obtain ⟨d, hd⟩ := J.cover T v hv
    exact ⟨(c, d), by simp only [LandsIn, Form.eval_mul]; exact IsUnit.mul hc hd⟩
  · intro T v hv p h
    obtain ⟨hc, hd⟩ := key T v hv p h
    exact ⟨(I.le T v hv _ hc).1, (J.le T v hv _ hd).2⟩
  · intro T v hv p h
    obtain ⟨hc, hd⟩ := key T v hv p h
    have h1 := (I.le T v hv _ hc).2
    have h2 := (J.le T v hv _ hd).1
    obtain ⟨d1, u1⟩ := I.unit T v hv _ hc
    obtain ⟨d2, u2⟩ := J.unit T v hv _ hd
    refine ⟨Frac.den_mul (Frac.den_mul d1 (M.regular T v hv _ _ h1 h2)) d2, ?_⟩
    simp only [Frac.eval_mul]
    exact (u1.mul (M.isUnit_transition hv h1 h2)).mul u2
  · intro T v hv p q hp hq
    obtain ⟨hc, hd⟩ := key T v hv p hp
    obtain ⟨hc', hd'⟩ := key T v hv q hq
    have a1 := (I.le T v hv _ hc).2
    have a2 := (I.le T v hv _ hc').2
    have b1 := (J.le T v hv _ hd).1
    have b2 := (J.le T v hv _ hd').1
    have hI := I.compat T v hv _ _ hc hc'
    have hJ := J.compat T v hv _ _ hd hd'
    have m1 := M.transition_trans T v hv _ _ _ a1 b1 b2
    have m2 := M.transition_trans T v hv _ _ _ a1 a2 b2
    simp only [Frac.eval_mul]
    linear_combination ((I.u p.1).eval v * (M.transition (I.f p.1) (J.e p.2)).eval v) * hJ
      + ((I.u p.1).eval v * (J.u q.2).eval v) * m1
      - ((I.u p.1).eval v * (J.u q.2).eval v) * m2
      + ((M.transition (I.f q.1) (J.e q.2)).eval v * (J.u q.2).eval v) * hI

end LineBundle

/-! ## The Picard group -/

/-- Cocycles up to isomorphism. -/
instance LineBundle.setoid (X : ProjVar k ι) : Setoid (Σ κ : Type, LineBundle X κ) where
  r a b := LineBundle.IsIsomorphic a.2 b.2
  iseqv := ⟨fun a ↦ .refl a.2, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

def Pic (X : ProjVar k ι) : Type 1 := Quotient (LineBundle.setoid X)

namespace LineBundle

variable {X : ProjVar k ι} {Y : ProjVar k ι'} {κ μ ν : Type}
  (L : LineBundle X κ) (M : LineBundle X μ)

def picClass : Pic X := Quotient.mk (LineBundle.setoid X) ⟨κ, L⟩

lemma picClass_eq_iff : L.picClass = M.picClass ↔ IsIsomorphic L M := Quotient.eq

lemma picClass_eq_of_le (e : μ → κ)
    (hc : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ a, LandsIn v (M.chart a) →
      LandsIn v (L.chart (e a)))
    (hg : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ a b, LandsIn v (M.chart a) →
      LandsIn v (M.chart b) → (M.transition a b).eval v = (L.transition (e a) (e b)).eval v) :
    M.picClass = L.picClass :=
  (picClass_eq_iff M L).2 (isIsomorphic_of_refine L M e hc hg)

lemma IsIsomorphic.mul {L : LineBundle X κ} {L' : LineBundle X μ} {M : LineBundle X ν}
    {ν' : Type} {M' : LineBundle X ν'} :
    IsIsomorphic L L' → IsIsomorphic M M' → IsIsomorphic (L.mul M) (L'.mul M') := by
  rintro ⟨I⟩ ⟨J⟩
  have key : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ p : I.ρ × J.ρ,
      LandsIn v ((I.r p.1).mul (J.r p.2)) → LandsIn v (I.r p.1) ∧ LandsIn v (J.r p.2) := by
    intro T v _ p h
    simpa only [LandsIn, Form.eval_mul, IsUnit.mul_iff] using h
  refine ⟨{ ρ := I.ρ × J.ρ, r := fun p ↦ (I.r p.1).mul (J.r p.2)
            e := fun p ↦ (I.e p.1, J.e p.2), f := fun p ↦ (I.f p.1, J.f p.2)
            u := fun p ↦ (I.u p.1).mul (J.u p.2), cover := ?_, le := ?_, unit := ?_
            compat := ?_ }⟩
  · intro T v hv
    obtain ⟨c, hc⟩ := I.cover T v hv
    obtain ⟨d, hd⟩ := J.cover T v hv
    exact ⟨(c, d), by simp only [LandsIn, Form.eval_mul]; exact IsUnit.mul hc hd⟩
  · intro T v hv p h
    obtain ⟨hc, hd⟩ := key T v hv p h
    simp only [LineBundle.mul, LandsIn, Form.eval_mul]
    exact ⟨IsUnit.mul (I.le T v hv _ hc).1 (J.le T v hv _ hd).1,
      IsUnit.mul (I.le T v hv _ hc).2 (J.le T v hv _ hd).2⟩
  · intro T v hv p h
    obtain ⟨hc, hd⟩ := key T v hv p h
    refine ⟨Frac.den_mul (I.unit T v hv _ hc).1 (J.unit T v hv _ hd).1, ?_⟩
    rw [Frac.eval_mul]
    exact (I.unit T v hv _ hc).2.mul (J.unit T v hv _ hd).2
  · intro T v hv p q hp hq
    obtain ⟨hc, hd⟩ := key T v hv p hp
    obtain ⟨hc', hd'⟩ := key T v hv q hq
    have hI := I.compat T v hv _ _ hc hc'
    have hJ := J.compat T v hv _ _ hd hd'
    simp only [LineBundle.mul, Frac.eval_mul]
    linear_combination ((J.u p.2).eval v * (M'.transition (J.f p.2) (J.f q.2)).eval v) * hI
      + ((L.transition (I.e p.1) (I.e q.1)).eval v * (I.u q.1).eval v) * hJ

lemma IsIsomorphic.inv {L : LineBundle X κ} {M : LineBundle X μ} :
    IsIsomorphic L M → IsIsomorphic L.inv M.inv := by
  rintro ⟨I⟩
  refine ⟨{ ρ := I.ρ, r := I.r, e := I.e, f := I.f, u := fun c ↦ (I.u c).inv, cover := I.cover
            le := I.le, unit := ?_, compat := ?_ }⟩
  · intro T v hv c h
    obtain ⟨hd, hu⟩ := I.unit T v hv c h
    exact ⟨Frac.den_of_isUnit_num_eval hd hu,
      .of_mul_eq_one _ ((mul_comm _ _).trans (Frac.eval_mul_eval_inv hd hu))⟩
  · intro T v hv c d hc hd
    have h := I.compat T v hv d c hd hc
    have h1 := Frac.eval_mul_eval_inv (I.unit T v hv c hc).1 (I.unit T v hv c hc).2
    have h2 := Frac.eval_mul_eval_inv (I.unit T v hv d hd).1 (I.unit T v hv d hd).2
    change (I.u c).inv.eval v * (M.transition (I.f d) (I.f c)).eval v =
      (L.transition (I.e d) (I.e c)).eval v * (I.u d).inv.eval v
    linear_combination ((I.u c).inv.eval v * (I.u d).inv.eval v) * h
      - ((M.transition (I.f d) (I.f c)).eval v * (I.u c).inv.eval v) * h2
      + ((L.transition (I.e d) (I.e c)).eval v * (I.u d).inv.eval v) * h1

lemma picClass_mul_comm : (L.mul M).picClass = (M.mul L).picClass := by
  refine picClass_eq_of_le _ _ Prod.swap (fun T v _ a h ↦ ?_) fun T v _ a b _ _ ↦ ?_
  · simpa only [mul, LandsIn, Form.eval_mul, Prod.fst_swap, Prod.snd_swap, mul_comm] using h
  · simp only [mul, Frac.eval_mul, Prod.fst_swap, Prod.snd_swap, mul_comm]

lemma picClass_mul_assoc (N : LineBundle X ν) :
    ((L.mul M).mul N).picClass = (L.mul (M.mul N)).picClass := by
  refine picClass_eq_of_le _ _ (fun p ↦ (p.1.1, p.1.2, p.2)) (fun T v _ a h ↦ ?_)
    fun T v _ a b _ _ ↦ ?_
  · simpa only [mul, LandsIn, Form.eval_mul, mul_assoc] using h
  · simp only [mul, Frac.eval_mul, mul_assoc]

lemma picClass_mul_one : (L.mul (one X)).picClass = L.picClass := by
  refine picClass_eq_of_le _ _ Prod.fst (fun T v _ a h ↦ ?_) fun T v _ a b _ _ ↦ ?_
  · simpa [mul, one, LandsIn] using h
  · simp [mul, one]

/-- `L⁻¹ ⊗ L` is trivial: the frame is `u_(i,j) = g_ji`. -/
lemma picClass_inv_mul : (L.inv.mul L).picClass = (one X).picClass := by
  have key : ∀ (T : TestRing k) (v : ι → T.A), X.IsPoint v → ∀ p : κ × κ,
      LandsIn v ((L.chart p.1).mul (L.chart p.2)) →
        LandsIn v (L.chart p.1) ∧ LandsIn v (L.chart p.2) := by
    intro T v _ p h
    simpa only [LandsIn, Form.eval_mul, IsUnit.mul_iff] using h
  refine (picClass_eq_iff _ _).2 ⟨{
      ρ := κ × κ,
      r := fun p ↦ (L.chart p.1).mul (L.chart p.2), e := _root_.id, f := fun _ ↦ (),
      u := fun p ↦ L.transition p.2 p.1,
      cover := (L.inv.mul L).cover, le := ?_, unit := ?_, compat := ?_ }⟩
  · intro T v hv p h
    exact ⟨h, by simp [one, LandsIn]⟩
  · intro T v hv p h
    obtain ⟨h1, h2⟩ := key T v hv p h
    exact ⟨L.regular T v hv _ _ h2 h1, L.isUnit_transition hv h2 h1⟩
  · intro T v hv p q hp hq
    obtain ⟨p1, p2⟩ := key T v hv p hp
    obtain ⟨q1, q2⟩ := key T v hv q hq
    have m1 := L.transition_trans T v hv _ _ _ p2 q2 q1
    have m2 := L.transition_trans T v hv _ _ _ p2 q1 p1
    simp only [mul, inv, one, _root_.id, Frac.eval_mul, Frac.eval_one, mul_one]
    linear_combination -m2 - (L.transition q.1 p.1).eval v * m1

end LineBundle

namespace Pic

variable {X : ProjVar k ι} {Y : ProjVar k ι'}

instance : Add (Pic X) :=
  ⟨Quotient.map₂ (fun a b ↦ ⟨_, a.2.mul b.2⟩) fun _ _ h _ _ h' ↦ h.mul h'⟩

instance : Neg (Pic X) := ⟨Quotient.map (fun a ↦ ⟨_, a.2.inv⟩) fun _ _ h ↦ h.inv⟩

instance : Zero (Pic X) := ⟨(LineBundle.one X).picClass⟩

instance : AddCommGroup (Pic X) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun a b c ↦ a.2.picClass_mul_assoc b.2 c.2
  add_comm a b := Quotient.inductionOn₂ a b fun a b ↦ a.2.picClass_mul_comm b.2
  add_zero a := Quotient.inductionOn a fun a ↦ a.2.picClass_mul_one
  zero_add a := Quotient.inductionOn a fun a ↦
    ((LineBundle.one X).picClass_mul_comm a.2).trans a.2.picClass_mul_one
  neg_add_cancel a := Quotient.inductionOn a fun a ↦ a.2.picClass_inv_mul
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma exists_picClass_eq (c : Pic X) : ∃ (κ : Type) (L : LineBundle X κ), L.picClass = c :=
  Quotient.inductionOn c fun a ↦ ⟨a.1, a.2, rfl⟩

/-- Pulling back preserves isomorphism: substitute the tuples into the refinement and the units. -/
lemma _root_.New.LineBundle.IsIsomorphic.pull {κ μ : Type} {L : LineBundle X κ}
    {M : LineBundle X μ} (f : Mor Y X) :
    LineBundle.IsIsomorphic L M → LineBundle.IsIsomorphic (L.pull f) (M.pull f) := by
  rintro ⟨I⟩
  have key : ∀ (T : TestRing k) (v : ι' → T.A), Y.IsPoint v → ∀ p : I.ρ × f.κ,
      LandsIn v ((f.chart p.2).mul ((I.r p.1).subst (f.tup p.2) (f.deg p.2) (f.deg_tup p.2))) →
      LandsIn v (f.chart p.2) ∧ LandsIn (f.app p.2 v) (I.r p.1) := by
    intro T v _ p h
    simp only [LandsIn, Form.eval_mul, Form.eval_subst, IsUnit.mul_iff] at h
    exact h
  refine ⟨{ ρ := I.ρ × f.κ,
            r := fun p ↦ (f.chart p.2).mul
              ((I.r p.1).subst (f.tup p.2) (f.deg p.2) (f.deg_tup p.2)),
            e := fun p ↦ (I.e p.1, p.2), f := fun p ↦ (I.f p.1, p.2),
            u := fun p ↦ (I.u p.1).subst (f.tup p.2) (f.deg p.2) (f.deg_tup p.2),
            cover := ?_, le := ?_, unit := ?_, compat := ?_ }⟩
  · intro T v hv
    obtain ⟨c, hc⟩ := f.cover T v hv
    obtain ⟨d, hd⟩ := I.cover T _ (f.maps T v hv c hc)
    refine ⟨(d, c), ?_⟩
    simp only [LandsIn, Form.eval_mul, Form.eval_subst] at hd ⊢
    exact IsUnit.mul hc hd
  · intro T v hv p h
    obtain ⟨hc, hr⟩ := key T v hv p h
    have h' := I.le T _ (f.maps T v hv _ hc) _ hr
    simp only [LineBundle.pull, LandsIn, Form.eval_mul, Form.eval_subst]
    exact ⟨IsUnit.mul hc h'.1, IsUnit.mul hc h'.2⟩
  · intro T v hv p h
    obtain ⟨hc, hr⟩ := key T v hv p h
    rw [Frac.den_subst, Frac.eval_subst]
    exact I.unit T _ (f.maps T v hv _ hc) _ hr
  · intro T v hv p q hp hq
    obtain ⟨hc, hr⟩ := key T v hv p hp
    obtain ⟨hc', hr'⟩ := key T v hv q hq
    have g := f.glue T v hv _ _ hc hc'
    have hr'' : LandsIn (f.app p.2 v) (I.r q.1) :=
      ((I.r q.1).isUnit_eval_iff_of_proportional g).1 hr'
    have h := I.compat T _ (f.maps T v hv _ hc) _ _ hr hr''
    simp only [LineBundle.pull, Frac.eval_subst]
    rw [(I.u q.1).eval_of_proportional g]
    exact h

/-- Pull-back commutes with tensor product. -/
lemma _root_.New.LineBundle.picClass_pull_mul {κ μ : Type} (L : LineBundle X κ)
    (M : LineBundle X μ) (f : Mor Y X) :
    ((L.pull f).mul (M.pull f)).picClass = ((L.mul M).pull f).picClass := by
  refine LineBundle.picClass_eq_of_le _ _ (fun p ↦ ((p.1.1, p.2.1), p.1.2)) (fun T v hv a h ↦ ?_)
    fun T v hv a b ha hb ↦ ?_
  · simp only [LineBundle.mul, LineBundle.pull, LandsIn, Form.eval_mul, Form.eval_subst,
      IsUnit.mul_iff] at h ⊢
    have g := f.glue T v hv _ _ h.1.1 h.2.1
    exact ⟨h.1.1, h.1.2, ((M.chart a.2.1).isUnit_eval_iff_of_proportional g).1 h.2.2⟩
  · simp only [LineBundle.mul, LineBundle.pull, LandsIn, Form.eval_mul, Form.eval_subst,
      IsUnit.mul_iff] at ha hb
    have g := f.glue T v hv _ _ ha.1.1 ha.2.1
    simp only [LineBundle.mul, LineBundle.pull, Frac.eval_mul, Frac.eval_subst]
    rw [(M.transition a.2.1 b.2.1).eval_of_proportional g]

/-- Pull-back on classes. -/
def pull (f : Mor Y X) : Pic X →+ Pic Y :=
  AddMonoidHom.mk'
    (Quotient.map (fun a ↦ ⟨_, a.2.pull f⟩) fun _ _ h ↦ LineBundle.IsIsomorphic.pull f h)
    fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ (a.2.picClass_pull_mul b.2 f).symm

lemma pull_picClass (f : Mor Y X) {κ : Type} (L : LineBundle X κ) :
    pull f L.picClass = (L.pull f).picClass := rfl

end Pic

namespace LineBundle

variable {X : ProjVar k ι} {κ : Type} (L : LineBundle X κ)

/-- At a point with values in a local ring every bundle is trivial: the cocycle is a coboundary
`g_ij = c_i / c_j`. -/
lemma exists_trivialisation_at (T : TestRing k) (v : ι → T.A) (hv : X.IsPoint v) :
    ∃ c : κ → T.A, (∀ i, LandsIn v (L.chart i) → IsUnit (c i)) ∧
      ∀ i j, LandsIn v (L.chart i) → LandsIn v (L.chart j) →
        c i = (L.transition i j).eval v * c j := by
  obtain ⟨i₀, h₀⟩ := L.cover T v hv
  exact ⟨fun i ↦ (L.transition i i₀).eval v, fun i hi ↦ L.isUnit_transition hv hi h₀,
    fun i j hi hj ↦ (L.transition_trans T v hv i j i₀ hi hj h₀).symm⟩

end LineBundle

/-- Faithfully flat descent of elements: `b ∈ B` with `b ⊗ 1 = 1 ⊗ b` comes from `A`. -/
lemma mem_range_algebraMap_of_tmul_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] (b : B)
    (h : TensorProduct.tmul A b (1 : B) = TensorProduct.tmul A (1 : B) b) :
    b ∈ Set.range (algebraMap A B) := by
  sorry -- after tensoring with B the sequence A → B ⇉ B ⊗ B splits; then reflect exactness

end New

end
