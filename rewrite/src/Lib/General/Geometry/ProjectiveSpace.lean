import Lib.General.Geometry.LineBundles

/-!
# Projective space, linear systems, Segre and Veronese in coordinates

Model. Projective space is nonzero vectors up to units. A linear system on a cocycle is a table of
ratios `coord i j` (the `j`-th homogeneous coordinate divided by the `i`-th one), defined on the whole
chart `i`; it is the same thing as a morphism to projective space given by tuples of forms. The Segre
map is the outer product (a rank one matrix) and the Veronese map is the vector of all monomials.
-/

noncomputable section

open MvPolynomial

namespace New

variable {k : Type} [CommRing k] {ι ι' κ μ : Type}

/-- Projective space over `k` with coordinates indexed by `ι`. -/
abbrev ProjSpace (k : Type) [CommRing k] (ι : Type) : ProjVar k ι := ProjVar.space k ι

lemma ProjSpace.isPoint_iff {A : Type*} [CommRing A] [Algebra k A] (v : ι → A) :
    (ProjSpace k ι).IsPoint v ↔ ∃ i, IsUnit (v i) := by
  simp [ProjVar.IsPoint, ProjVar.IsSol, ProjVar.space]

/-- The affine coordinate `X_j / X_i`. -/
def ProjSpace.coordRatio (i j : ι) : Frac k ι :=
  ⟨X j, X i, 1, isHomogeneous_X k j, isHomogeneous_X k i⟩

@[simp] lemma ProjSpace.eval_coordRatio {A : Type*} [CommRing A] [Algebra k A] (i j : ι)
    (v : ι → A) : (ProjSpace.coordRatio (k := k) i j).eval v = v j * Ring.inverse (v i) := by
  simp [ProjSpace.coordRatio, Frac.eval]

@[simp] lemma ProjSpace.den_coordRatio {A : Type*} [CommRing A] [Algebra k A] (i j : ι)
    (v : ι → A) : (ProjSpace.coordRatio (k := k) i j).Den v ↔ IsUnit (v i) := by
  simp [ProjSpace.coordRatio, Frac.Den]

/-- The bundle `O(1)` on a projective zero set: charts `X_i ≠ 0`, cocycle `X_j / X_i`. -/
def ProjVar.hyperplaneBundle (V : ProjVar k ι) : LineBundle V ι where
  chart := Form.var
  transition i j := ProjSpace.coordRatio i j
  cover _ v hv := by simpa [LandsIn] using hv.2
  regular _ v _ i j hi _ := by simpa [LandsIn] using hi
  transition_self _ v _ i hi := by
    simp only [LandsIn, Form.eval_var] at hi
    simp [Ring.mul_inverse_cancel _ hi]
  transition_trans _ v _ i j l _ hj _ := by
    simp only [LandsIn, Form.eval_var] at hj
    simp only [ProjSpace.eval_coordRatio]
    calc v j * Ring.inverse (v i) * (v l * Ring.inverse (v j))
        = (v j * Ring.inverse (v j)) * (v l * Ring.inverse (v i)) := by ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hj, one_mul]

abbrev ProjSpace.hyperplaneBundle (k : Type) [CommRing k] (ι : Type) :
    LineBundle (ProjSpace k ι) ι := (ProjSpace k ι).hyperplaneBundle

/-- The affine chart `X_i ≠ 0`: every point there has a representative with `i`-th coordinate `1`,
which solves the dehomogenised equations. -/
lemma ProjVar.exists_affine_representative {V : ProjVar k ι} {A : Type*} [CommRing A]
    [Algebra k A] {v : ι → A} (hv : V.IsPoint v) {i : ι} (hi : IsUnit (v i)) :
    ∃ w : ι → A, Proportional v w ∧ w i = 1 ∧ V.IsPoint w := by
  obtain ⟨u, hu⟩ := hi
  have h : Proportional v fun j ↦ (u⁻¹ : Aˣ) * v j := ⟨_, Units.isUnit _, rfl⟩
  exact ⟨_, h, by simp [← hu], hv.of_proportional h⟩

namespace LineBundle

variable {V : ProjVar k ι} {W : ProjVar k ι'}

/-- A linear system on the cocycle `L`: `coord i j` is `x_j / x_i` on the chart `i`. -/
structure LinearSystem (L : LineBundle V κ) where
  coord : κ → κ → Frac k ι
  regular : ∀ (T : TestRing k) (v : ι → T.A), V.IsPoint v → ∀ i j, LandsIn v (L.chart i) →
    (coord i j).Den v
  coord_self : ∀ (T : TestRing k) (v : ι → T.A), V.IsPoint v → ∀ i, LandsIn v (L.chart i) →
    (coord i i).eval v = 1
  cocycle : ∀ (T : TestRing k) (v : ι → T.A), V.IsPoint v → ∀ i l j, LandsIn v (L.chart i) →
    LandsIn v (L.chart l) → (coord i j).eval v = (coord i l).eval v * (coord l j).eval v
  agrees : ∀ (T : TestRing k) (v : ι → T.A), V.IsPoint v → ∀ i j, LandsIn v (L.chart i) →
    LandsIn v (L.chart j) → (coord i j).eval v = (L.transition i j).eval v
  isUnit_iff : ∀ (T : TestRing k) (v : ι → T.A), V.IsPoint v → ∀ i j, LandsIn v (L.chart i) →
    (LandsIn v (L.chart j) ↔ IsUnit ((coord i j).eval v))

def IsLinearSystem (L : LineBundle V κ) : Prop := Nonempty L.LinearSystem

variable {L : LineBundle V κ} {M : LineBundle V μ}

/-- `w` is a vector of homogeneous coordinates of the point `v`. -/
def LinearSystem.IsHomogeneousCoords (S : L.LinearSystem) {T : TestRing k} (v : ι → T.A)
    (w : κ → T.A) : Prop :=
  (∀ j, LandsIn v (L.chart j) ↔ IsUnit (w j)) ∧
  ∀ i j, LandsIn v (L.chart i) → (S.coord i j).eval v = w j * Ring.inverse (w i)

lemma LinearSystem.isHomogeneousCoords_coord (S : L.LinearSystem) {T : TestRing k} {v : ι → T.A}
    (hv : V.IsPoint v) {i : κ} (hi : LandsIn v (L.chart i)) :
    S.IsHomogeneousCoords v fun j ↦ (S.coord i j).eval v := by
  refine ⟨fun j ↦ S.isUnit_iff T v hv i j hi, fun l j hl ↦ ?_⟩
  have h := (S.isUnit_iff T v hv i l hi).1 hl
  beta_reduce
  rw [S.cocycle T v hv i l j hi hl, mul_comm ((S.coord i l).eval v), mul_assoc,
    Ring.mul_inverse_cancel _ h, mul_one]

/-- The linear system separates points chart by chart: `L` embeds `V`. -/
def LinearSystem.Separates (S : L.LinearSystem) : Prop :=
  ∀ (T : TestRing k) (a b : ι → T.A), V.IsPoint a → V.IsPoint b → ∀ i, LandsIn a (L.chart i) →
    LandsIn b (L.chart i) → (∀ j, (S.coord i j).eval a = (S.coord i j).eval b) → Proportional a b

/-- `L` is a linear system that separates points. (Properness is automatic for zero sets.) -/
def IsProjEmbedding (L : LineBundle V κ) : Prop := ∃ S : L.LinearSystem, S.Separates

lemma IsProjEmbedding.isLinearSystem (h : L.IsProjEmbedding) : L.IsLinearSystem :=
  h.elim fun S _ ↦ ⟨S⟩

lemma LinearSystem.Separates.proportional_of_coords {S : L.LinearSystem} (hS : S.Separates)
    {T : TestRing k} {a b : ι → T.A} (ha : V.IsPoint a) (hb : V.IsPoint b) {w : κ → T.A}
    (hwa : S.IsHomogeneousCoords a w) (hwb : S.IsHomogeneousCoords b w) : Proportional a b := by
  obtain ⟨i, hi⟩ := L.cover T a ha
  have hib : LandsIn b (L.chart i) := (hwb.1 i).2 ((hwa.1 i).1 hi)
  exact hS T a b ha hb i hi hib fun j ↦ by rw [hwa.2 i j hi, hwb.2 i j hib]

/-- The column `coord i j`, as `j` varies, is the `j`-th coordinate section. -/
def LinearSystem.coordSection (S : L.LinearSystem) (j : κ) : κ → Frac k ι := fun i ↦ S.coord i j

lemma LinearSystem.isSection (S : L.LinearSystem) (j : κ) : L.IsSection (S.coordSection j) := by
  refine ⟨fun T v hv i hi ↦ S.regular T v hv i j hi, fun T v hv i l hi hl ↦ ?_⟩
  rw [← S.agrees T v hv i l hi hl]
  exact S.cocycle T v hv i l j hi hl

/-- The `j`-th coordinate as an element of `H⁰(L)`. -/
def LinearSystem.coordH0 (S : L.LinearSystem) (j : κ) : L.H0 :=
  ⟨L.values (S.coordSection j), _, S.isSection j, rfl⟩

/-- The standard charts and ratios are a linear system, and it separates points. -/
def _root_.New.ProjVar.standardSystem (V : ProjVar k ι) : V.hyperplaneBundle.LinearSystem where
  coord i j := ProjSpace.coordRatio i j
  regular _ v _ i j hi := by simpa [LandsIn, ProjVar.hyperplaneBundle] using hi
  coord_self _ v hv i hi := V.hyperplaneBundle.transition_self _ v hv i hi
  cocycle _ v _ i l j _ hl := by
    simp only [ProjVar.hyperplaneBundle, LandsIn, Form.eval_var] at hl
    simp only [ProjSpace.eval_coordRatio]
    calc v j * Ring.inverse (v i)
        = (v l * Ring.inverse (v l)) * (v j * Ring.inverse (v i)) := by
          rw [Ring.mul_inverse_cancel _ hl, one_mul]
      _ = _ := by ring
  agrees _ _ _ _ _ _ _ := rfl
  isUnit_iff _ v _ i j hi := by
    simp only [ProjVar.hyperplaneBundle, LandsIn, Form.eval_var, ProjSpace.eval_coordRatio,
      IsUnit.mul_iff] at hi ⊢
    exact ⟨fun h ↦ ⟨h, hi.ringInverse⟩, fun h ↦ h.1⟩

lemma _root_.New.ProjVar.standardSystem_separates (V : ProjVar k ι) :
    V.standardSystem.Separates := by
  intro T a b _ _ i hi hib h
  simp only [ProjVar.hyperplaneBundle, LandsIn, Form.eval_var] at hi hib
  obtain ⟨u, hu⟩ := hi
  refine ⟨b i * (u⁻¹ : T.Aˣ), hib.mul (Units.isUnit _), funext fun j ↦ ?_⟩
  have hj := h j
  simp only [ProjVar.standardSystem, ProjSpace.eval_coordRatio] at hj
  rw [← hu, Ring.inverse_unit] at hj
  calc b j = b j * Ring.inverse (b i) * b i := by
        rw [mul_assoc, Ring.inverse_mul_cancel _ hib, mul_one]
    _ = b i * (u⁻¹ : T.Aˣ) * a j := by rw [← hj]; ring

lemma _root_.New.ProjSpace.isLinearSystem_hyperplaneBundle :
    (ProjSpace.hyperplaneBundle k ι).IsLinearSystem := ⟨(ProjSpace k ι).standardSystem⟩

lemma _root_.New.isProjEmbedding_projSpace : (ProjSpace.hyperplaneBundle k ι).IsProjEmbedding :=
  ⟨_, (ProjSpace k ι).standardSystem_separates⟩

/-- Every projective zero set has an embedding. -/
def _root_.New.Variety.HasProjEmbedding (V : ProjVar k ι) : Prop :=
  ∃ (I : Type) (_ : Finite I) (P : LineBundle V I), P.IsProjEmbedding

lemma _root_.New.Variety.hasProjEmbedding [Finite ι] (V : ProjVar k ι) :
    New.Variety.HasProjEmbedding V :=
  ⟨ι, ‹_›, V.hyperplaneBundle, _, V.standardSystem_separates⟩

/-! ### Linear systems are the maps to projective space -/

section ToMor

variable [Fintype κ] [DecidableEq κ] (S : L.LinearSystem)

/-- `coord i j` multiplied by the product of all denominators of the chart `i`. -/
def LinearSystem.tupForm (i j : κ) : Form k ι :=
  Form.prod Finset.univ fun l ↦
    if l = j then ⟨(S.coord i l).num, (S.coord i l).deg, (S.coord i l).num_hom⟩
    else ⟨(S.coord i l).den, (S.coord i l).deg, (S.coord i l).den_hom⟩

lemma LinearSystem.eval_tupForm {T : TestRing k} {v : ι → T.A} (hv : V.IsPoint v) {i : κ}
    (hi : LandsIn v (L.chart i)) (j : κ) :
    (S.tupForm i j).eval v =
      (∏ l, aeval v (S.coord i l).den) * (S.coord i j).eval v := by
  have h (l : κ) : (if l = j then (⟨_, _, (S.coord i l).num_hom⟩ : Form k ι)
        else ⟨_, _, (S.coord i l).den_hom⟩).eval v =
      aeval v (S.coord i l).den * (if l = j then (S.coord i l).eval v else 1) := by
    split_ifs
    · change aeval v (S.coord i l).num = _
      rw [Frac.eval, mul_comm (aeval v (S.coord i l).num), ← mul_assoc,
        Ring.mul_inverse_cancel _ (S.regular T v hv i l hi), one_mul]
    · simp [Form.eval]
  simp only [LinearSystem.tupForm, Form.eval_prod, h, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.mem_univ, if_true]

lemma LinearSystem.isUnit_prod_den {T : TestRing k} {v : ι → T.A} (hv : V.IsPoint v) {i : κ}
    (hi : LandsIn v (L.chart i)) : IsUnit (∏ l, aeval v (S.coord i l).den) :=
  IsUnit.prod_univ_iff.2 fun l ↦ S.regular T v hv i l hi

/-- The morphism to projective space defined by a finite linear system. -/
def LinearSystem.toMor : Mor V (ProjSpace k κ) where
  κ := κ
  chart := L.chart
  tup := S.tupForm
  deg i := ∑ l, (S.coord i l).deg
  deg_tup i j := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    beta_reduce
    split_ifs <;> rfl
  cover := L.cover
  maps T v hv i hi := by
    rw [ProjSpace.isPoint_iff]
    refine ⟨i, ?_⟩
    rw [S.eval_tupForm hv hi, S.coord_self T v hv i hi, mul_one]
    exact S.isUnit_prod_den hv hi
  glue T v hv i c hi hc := by
    obtain ⟨a, ha⟩ := S.isUnit_prod_den hv hi
    have hci : IsUnit ((S.coord c i).eval v) := (S.isUnit_iff T v hv c i hc).1 hi
    refine ⟨(∏ l, aeval v (S.coord c l).den) * (S.coord c i).eval v * (a⁻¹ : T.Aˣ),
      ((S.isUnit_prod_den hv hc).mul hci).mul (Units.isUnit _), funext fun j ↦ ?_⟩
    beta_reduce
    rw [S.eval_tupForm hv hc, S.eval_tupForm hv hi, S.cocycle T v hv c i j hc hi, ← ha]
    linear_combination (-((∏ l, aeval v (S.coord c l).den) * (S.coord c i).eval v *
      (S.coord i j).eval v)) * a.inv_mul

/-- `L` is the pull-back of `O(1)` under its morphism. -/
lemma LinearSystem.picClass_pull_toMor :
    ((ProjSpace.hyperplaneBundle k κ).pull S.toMor).picClass = L.picClass := by
  have key : ∀ (T : TestRing k) (v : ι → T.A), V.IsPoint v → ∀ p : κ × κ,
      LandsIn v (((ProjSpace.hyperplaneBundle k κ).pull S.toMor).chart p) →
        LandsIn v (L.chart p.2) ∧ IsUnit ((S.coord p.2 p.1).eval v) ∧
          LandsIn v (L.chart p.1) := by
    intro T v hv p h
    simp only [LineBundle.pull, ProjVar.hyperplaneBundle, LinearSystem.toMor, LandsIn,
      Form.eval_mul, Form.eval_subst, Form.eval_var, IsUnit.mul_iff] at h
    obtain ⟨hc, hw⟩ := h
    rw [S.eval_tupForm hv hc, IsUnit.mul_iff] at hw
    exact ⟨hc, hw.2, (S.isUnit_iff T v hv _ _ hc).2 hw.2⟩
  refine picClass_eq_of_le _ _ Prod.fst (fun T v hv p h ↦ (key T v hv p h).2.2)
    fun T v hv p q hp hq ↦ ?_
  obtain ⟨hc, hu, hj⟩ := key T v hv p hp
  obtain ⟨_, _, hm⟩ := key T v hv q hq
  change (((ProjSpace.coordRatio (k := k) p.1 q.1).subst (S.tupForm p.2) _ _).eval v) = _
  erw [Frac.eval_subst]
  rw [ProjSpace.eval_coordRatio, S.eval_tupForm hv hc, S.eval_tupForm hv hc,
    ← S.agrees T v hv _ _ hj hm, S.cocycle T v hv p.2 p.1 q.1 hc hj, Ring.mul_inverse_rev]
  have h1 := Ring.mul_inverse_cancel _ (S.isUnit_prod_den hv hc)
  have h2 := Ring.mul_inverse_cancel _ hu
  linear_combination ((S.coord p.1 q.1).eval v * (S.coord p.2 p.1).eval v *
      Ring.inverse ((S.coord p.2 p.1).eval v)) * h1 + (S.coord p.1 q.1).eval v * h2

end ToMor

/-! ### Segre and Veronese -/

section Pi

variable {Λ : Type} [Fintype Λ] {ν : Λ → Type} (N : ∀ l : Λ, LineBundle V (ν l))

lemma landsIn_prodChart {T : TestRing k} {v : ι → T.A} (i : ∀ l, ν l) :
    LandsIn v (Form.prod Finset.univ fun a ↦ (N a).chart (i a)) ↔
      ∀ a, LandsIn v ((N a).chart (i a)) := by
  simp only [LandsIn, Form.eval_prod, IsUnit.prod_univ_iff]

/-- The product of the bundles `N a`, `a ∈ s`, on the product charts (all factors). -/
def pi (s : Finset Λ := Finset.univ) : LineBundle V (∀ l : Λ, ν l) where
  chart i := Form.prod Finset.univ fun a ↦ (N a).chart (i a)
  transition i j := Frac.prod s fun a ↦ (N a).transition (i a) (j a)
  cover T v hv := by
    choose i hi using fun a ↦ (N a).cover T v hv
    exact ⟨i, (landsIn_prodChart N i).2 hi⟩
  regular T v hv i j hi hj := by
    rw [landsIn_prodChart] at hi hj
    simp only [Frac.Den, Frac.prod, map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one
      fun a _ ↦ (N a).regular T v hv _ _ (hi a) (hj a)
  transition_self T v hv i hi := by
    rw [landsIn_prodChart] at hi
    have h : ∀ (t : Finset Λ),
        (Frac.prod t fun a ↦ (N a).transition (i a) (i a)).eval v =
          ∏ a ∈ t, ((N a).transition (i a) (i a)).eval v := fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp [Frac.prod, Frac.eval]
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, ← ih]
        simp only [Frac.eval, Frac.prod, map_prod, map_mul, Finset.prod_insert ha, Ring.mul_inverse_rev]
        ring
    rw [h]
    exact Finset.prod_eq_one fun a _ ↦ (N a).transition_self T v hv _ (hi a)
  transition_trans T v hv i j l hi hj hl := by
    rw [landsIn_prodChart] at hi hj hl
    have h (x y : ∀ l, ν l) :
        (Frac.prod s fun a ↦ (N a).transition (x a) (y a)).eval v =
          ∏ a ∈ s, ((N a).transition (x a) (y a)).eval v := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [Frac.prod, Frac.eval]
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, ← ih]
        simp only [Frac.eval, Frac.prod, map_prod, map_mul, Finset.prod_insert ha, Ring.mul_inverse_rev]
        ring
    simp only [h, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦
      (N a).transition_trans T v hv _ _ _ (hi a) (hj a) (hl a)

/-- Value of a product of ratios. -/
lemma _root_.New.Frac.eval_prod {A : Type*} [CommRing A] [Algebra k A] (s : Finset Λ)
    (F : Λ → Frac k ι) (v : ι → A) : (Frac.prod s F).eval v = ∏ a ∈ s, (F a).eval v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Frac.prod, Frac.eval]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, ← ih]
    simp only [Frac.eval, Frac.prod, map_prod, map_mul, Finset.prod_insert ha, Ring.mul_inverse_rev]
    ring

/-- The class of a product is the sum of the classes. -/
lemma picClass_pi (s : Finset Λ) : (pi N s).picClass = ∑ a ∈ s, (N a).picClass := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    change _ = (one V).picClass
    refine picClass_eq_of_le (one V) _ (fun _ ↦ ()) (fun _ _ _ _ _ ↦ by simp [one, LandsIn])
      fun _ _ _ _ _ _ _ ↦ ?_
    simp [pi, one, Frac.eval_prod]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, ← ih]
    change _ = ((N a).mul (pi N t)).picClass
    refine picClass_eq_of_le ((N a).mul (pi N t)) _ (fun i ↦ (i a, i)) (fun T v _ i h ↦ ?_)
      fun T v _ i j _ _ ↦ ?_
    · have h' := (landsIn_prodChart N i).1 h
      simp only [mul, LandsIn, Form.eval_mul]
      exact IsUnit.mul (h' a) h
    · simp [pi, mul, Frac.eval_prod, Finset.prod_insert ha]

/-- The Segre product of linear systems. -/
def LinearSystem.pi (S : ∀ a, (N a).LinearSystem) : (LineBundle.pi N).LinearSystem where
  coord i j := Frac.prod Finset.univ fun a ↦ (S a).coord (i a) (j a)
  regular T v hv i j hi := by
    have hi' := (landsIn_prodChart N i).1 hi
    simp only [Frac.Den, Frac.prod, map_prod]
    exact IsUnit.prod_univ_iff.2 fun a ↦ (S a).regular T v hv _ _ (hi' a)
  coord_self T v hv i hi := by
    have hi' := (landsIn_prodChart N i).1 hi
    rw [Frac.eval_prod]
    exact Finset.prod_eq_one fun a _ ↦ (S a).coord_self T v hv _ (hi' a)
  cocycle T v hv i l j hi hl := by
    have hi' := (landsIn_prodChart N i).1 hi
    have hl' := (landsIn_prodChart N l).1 hl
    simp only [Frac.eval_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ (S a).cocycle T v hv _ _ _ (hi' a) (hl' a)
  agrees T v hv i j hi hj := by
    have hi' := (landsIn_prodChart N i).1 hi
    have hj' := (landsIn_prodChart N j).1 hj
    change (Frac.prod _ _).eval v = (Frac.prod _ _).eval v
    simp only [Frac.eval_prod]
    exact Finset.prod_congr rfl fun a _ ↦ (S a).agrees T v hv _ _ (hi' a) (hj' a)
  isUnit_iff T v hv i j hi := by
    have hi' := (landsIn_prodChart N i).1 hi
    refine (landsIn_prodChart N j).trans ?_
    rw [Frac.eval_prod, IsUnit.prod_univ_iff]
    exact forall_congr' fun a ↦ (S a).isUnit_iff T v hv _ _ (hi' a)

lemma IsLinearSystem.pi (h : ∀ a, (N a).IsLinearSystem) : (LineBundle.pi N).IsLinearSystem :=
  ⟨LinearSystem.pi N fun a ↦ (h a).some⟩

end Pi

variable (L) in
/-- The `m`-th power: for a linear system, the Veronese system of all degree `m` monomials. -/
def pow (m : ℕ) : LineBundle V (Fin m → κ) := pi fun _ : Fin m ↦ L

variable (L) in
lemma picClass_pow (m : ℕ) : (L.pow m).picClass = m • L.picClass := by
  simp [pow, picClass_pi]

/-- Veronese: a positive power of an embedding is an embedding. -/
lemma IsProjEmbedding.pow (h : L.IsProjEmbedding) {m : ℕ} (hm : m ≠ 0) :
    (L.pow m).IsProjEmbedding := by
  classical
  obtain ⟨S, hS⟩ := h
  refine ⟨LinearSystem.pi _ fun _ ↦ S, fun T a b ha hb c hca hcb hab ↦ ?_⟩
  let z : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hca' := (landsIn_prodChart (fun _ : Fin m ↦ L) c).1 hca
  have hcb' := (landsIn_prodChart (fun _ : Fin m ↦ L) c).1 hcb
  refine hS T a b ha hb (c z) (hca' z) (hcb' z) fun j ↦ ?_
  -- Change one entry of the multi-index: all other factors are `coord_self = 1`.
  have key (v : ι → T.A) (hv : V.IsPoint v) (hc : ∀ t : Fin m, LandsIn v (L.chart (c t))) :
      ((LinearSystem.pi (fun _ : Fin m ↦ L) fun _ ↦ S).coord c (Function.update c z j)).eval v =
        (S.coord (c z) j).eval v := by
    change (Frac.prod _ _).eval v = _
    rw [Frac.eval_prod, Finset.prod_eq_single z]
    · simp
    · intro t _ ht
      rw [Function.update_of_ne ht]
      exact S.coord_self T v hv _ (hc t)
    · simp
  rw [← key a ha hca', ← key b hb hcb']
  exact hab _

end LineBundle

/-! ## Products of zero sets: rank one matrices -/

namespace ProjVar

variable [Fintype ι] [Fintype ι'] (V : ProjVar k ι) (W : ProjVar k ι')

/-- The 2×2 minor `x_{ab} x_{cd} - x_{ad} x_{cb}`. -/
def minor (a c : ι) (b d : ι') : Form k (ι × ι') :=
  ⟨X (a, b) * X (c, d) - X (a, d) * X (c, b), 2,
    ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub
      ((isHomogeneous_X k _).mul (isHomogeneous_X k _))⟩

open scoped Classical in
/-- Segre product: rank one matrices whose columns lie in `V` and whose rows lie in `W`. -/
def prod : ProjVar k (ι × ι') :=
  ⟨(Finset.univ.image fun p : (ι × ι) × (ι' × ι') ↦ minor (k := k) p.1.1 p.1.2 p.2.1 p.2.2) ∪
    ((V.eqns ×ˢ Finset.univ).image fun p : Form k ι × ι' ↦
      p.1.subst (fun a ↦ Form.var (a, p.2)) 1 fun _ ↦ rfl) ∪
    ((W.eqns ×ˢ Finset.univ).image fun p : Form k ι' × ι ↦
      p.1.subst (fun b ↦ Form.var (p.2, b)) 1 fun _ ↦ rfl)⟩

variable {V W}

lemma isSol_prod {A : Type*} [CommRing A] [Algebra k A] (w : ι × ι' → A) :
    (V.prod W).IsSol w ↔
      (∀ a c b d, w (a, b) * w (c, d) = w (a, d) * w (c, b)) ∧
      (∀ b, V.IsSol fun a ↦ w (a, b)) ∧ (∀ a, W.IsSol fun b ↦ w (a, b)) := by
  sorry -- unfold the three blocks of equations; `eval_subst` and `eval_var`

/-- The outer product of two points is a point of the product. -/
lemma isPoint_outer {A : Type*} [CommRing A] [Algebra k A] {v : ι → A} {v' : ι' → A}
    (h : V.IsPoint v) (h' : W.IsPoint v') : (V.prod W).IsPoint fun p ↦ v p.1 * v' p.2 := by
  refine ⟨(isSol_prod _).2 ⟨fun a c b d ↦ by ring, fun b q hq ↦ ?_, fun a q hq ↦ ?_⟩, ?_⟩
  · have e : (fun a ↦ v a * v' b) = fun a ↦ v' b * v a := by funext; ring
    rw [e, q.eval_smul, h.1 q hq, mul_zero]
  · dsimp only
    rw [q.eval_smul, h'.1 q hq, mul_zero]
  · obtain ⟨i, hi⟩ := h.2
    obtain ⟨j, hj⟩ := h'.2
    exact ⟨(i, j), hi.mul hj⟩

/-- Every point of the product is an outer product: read a column and a row through a unit entry. -/
lemma exists_outer_of_isPoint {A : Type*} [CommRing A] [Algebra k A] {w : ι × ι' → A}
    (h : (V.prod W).IsPoint w) :
    ∃ (v : ι → A) (v' : ι' → A), V.IsPoint v ∧ W.IsPoint v' ∧ w = fun p ↦ v p.1 * v' p.2 := by
  obtain ⟨hs, ⟨a₀, b₀⟩, hu⟩ := h
  obtain ⟨hm, hc, hr⟩ := (isSol_prod w).1 hs
  obtain ⟨u, hu'⟩ := hu
  refine ⟨fun a ↦ w (a, b₀), fun b ↦ (u⁻¹ : Aˣ) * w (a₀, b), ⟨hc b₀, a₀, show IsUnit (w (a₀, b₀)) from hu' ▸ u.isUnit⟩,
    ⟨fun q hq ↦ ?_, b₀, ?_⟩, funext fun ⟨a, b⟩ ↦ ?_⟩
  · rw [q.eval_smul, hr a₀ q hq, mul_zero]
  · simp [← hu']
  · calc w (a, b) = (u⁻¹ : Aˣ) * (w (a, b) * w (a₀, b₀)) := by
          rw [← hu', mul_comm (w (a, b)), Units.inv_mul_cancel_left]
      _ = w (a, b₀) * ((u⁻¹ : Aˣ) * w (a₀, b)) := by rw [hm a a₀ b b₀]; ring

/-- The first projection, column by column. -/
def fstMor : Mor (V.prod W) V where
  κ := ι × ι'
  chart := Form.var
  tup c a := Form.var (a, c.2)
  deg _ := 1
  deg_tup _ _ := rfl
  cover _ w h := by simpa [LandsIn] using h.2
  maps T w h c hc := by
    simp only [LandsIn, Form.eval_var] at hc ⊢
    exact ⟨((isSol_prod w).1 h.1).2.1 c.2, c.1, hc⟩
  glue T w h c d hc hd := by
    simp only [LandsIn, Form.eval_var] at hc hd ⊢
    exact proportional_of_minors ⟨c.1, hc⟩ ⟨d.1, hd⟩ fun a b ↦
      (((isSol_prod w).1 h.1).1 a b c.2 d.2).trans (mul_comm _ _)

/-- The second projection, row by row. -/
def sndMor : Mor (V.prod W) W where
  κ := ι × ι'
  chart := Form.var
  tup c b := Form.var (c.1, b)
  deg _ := 1
  deg_tup _ _ := rfl
  cover _ w h := by simpa [LandsIn] using h.2
  maps T w h c hc := by
    simp only [LandsIn, Form.eval_var] at hc ⊢
    exact ⟨((isSol_prod w).1 h.1).2.2 c.1, c.2, hc⟩
  glue T w h c d hc hd := by
    simp only [LandsIn, Form.eval_var] at hc hd ⊢
    exact proportional_of_minors ⟨c.2, hc⟩ ⟨d.2, hd⟩ fun a b ↦ by
      rw [((isSol_prod w).1 h.1).1 c.1 d.1 a b, mul_comm]

end ProjVar

/-! ## Finite products -/

namespace ProjVar

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {ν : Λ → Type} [∀ l, Fintype (ν l)]
  [∀ l, DecidableEq (ν l)] (Z : ∀ l, ProjVar k (ν l))

/-- Exchange the `l`-th index between two multi-indices: the tensor of rank one equation. -/
def exchange (l : Λ) (c d : ∀ l, ν l) : Form k (∀ l, ν l) :=
  ⟨X c * X d - X (Function.update c l (d l)) * X (Function.update d l (c l)), 2,
    ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub
      ((isHomogeneous_X k _).mul (isHomogeneous_X k _))⟩

open scoped Classical in
/-- The product of finitely many zero sets, inside the rank one tensors. -/
def pi : ProjVar k (∀ l, ν l) :=
  ⟨(Finset.univ.image fun p : Λ × (∀ l, ν l) × (∀ l, ν l) ↦ exchange (k := k) p.1 p.2.1 p.2.2) ∪
    Finset.univ.biUnion fun l ↦ ((Z l).eqns ×ˢ Finset.univ).image
      fun p : Form k (ν l) × (∀ l, ν l) ↦
        p.1.subst (fun a ↦ Form.var (Function.update p.2 l a)) 1 fun _ ↦ rfl⟩

/-- Points of the product are exactly the outer products of points of the factors. -/
lemma isPoint_pi_iff (T : TestRing k) (w : (∀ l, ν l) → T.A) :
    (pi Z).IsPoint w ↔
      ∃ v : ∀ l, ν l → T.A, (∀ l, (Z l).IsPoint (v l)) ∧
        Proportional (fun c ↦ ∏ l, v l (c l)) w := by
  sorry -- divide by a unit entry `w c₀`; `v l a = w (update c₀ l a) / w c₀`; induct on entries ≠ c₀

end ProjVar

end New

end
