import Lib.Cohomology.Hodge.CupProduct
import Lib.General.Geometry.EtaleCharts

/-!
# Hodge test pairs as matrices; the universal tangent point of a chart

A test is a `k`-algebra `A` with a free module `A^ι`. A morphism `(A, ι) → (B, κ)` is an algebra map
`ring : A → B` and a `κ × ι` matrix `mat` over `B`; it acts on vectors by `v ↦ mat *ᵥ ring(v)`.
The module is read as infinitesimals: `A ⊕ A^ι` is first order Taylor expansion, so a map
`R → A ⊕ A^ι` is a point together with one tangent vector for each index. For a chart this is a
point and a matrix, which gives the universal point.
-/

noncomputable section

open CategoryTheory Functor Function ExteriorAlgebra Matrix

namespace New.Variety

section Exterior

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (m : M →ₛₗ[a] M')

/-! ## Semilinear maps on exterior algebras -/

/-- The ring map `⋀_T M → ⋀_{T'} M'` given on scalars by `a` and on vectors by `m`. -/
def exteriorMap : ExteriorAlgebra T M →+* ExteriorAlgebra T' M' :=
  letI : Algebra T (ExteriorAlgebra T' M') :=
    ((algebraMap T' (ExteriorAlgebra T' M')).comp a).toAlgebra' fun r x ↦ Algebra.commutes (a r) x
  let g : M →ₗ[T] ExteriorAlgebra T' M' :=
    { toFun := fun x ↦ ι T' (m x)
      map_add' := fun x y ↦ by rw [map_add, map_add]
      map_smul' := fun r x ↦ by
        change ι T' (m (r • x)) = algebraMap T' (ExteriorAlgebra T' M') (a r) * ι T' (m x)
        rw [m.map_smulₛₗ, map_smul, Algebra.smul_def] }
  (ExteriorAlgebra.lift T ⟨g, fun x ↦ ι_sq_zero (m x)⟩).toRingHom

@[simp]
lemma exteriorMap_iota (x : M) : exteriorMap m (ι T x) = ι T' (m x) := by
  letI : Algebra T (ExteriorAlgebra T' M') :=
    ((algebraMap T' (ExteriorAlgebra T' M')).comp a).toAlgebra' fun r y ↦ Algebra.commutes (a r) y
  exact ExteriorAlgebra.lift_ι_apply _ _ _ x

lemma exteriorMap_algebraMap (r : T) :
    exteriorMap m (algebraMap T (ExteriorAlgebra T M) r) =
      algebraMap T' (ExteriorAlgebra T' M') (a r) := by
  letI : Algebra T (ExteriorAlgebra T' M') :=
    ((algebraMap T' (ExteriorAlgebra T' M')).comp a).toAlgebra' fun r y ↦ Algebra.commutes (a r) y
  exact AlgHom.commutes (ExteriorAlgebra.lift T _) r

@[simp]
lemma exteriorMap_smul (r : T) (x : ExteriorAlgebra T M) :
    exteriorMap m (r • x) = a r • exteriorMap m x := by
  rw [Algebra.smul_def, map_mul, exteriorMap_algebraMap, ← Algebra.smul_def]

lemma exteriorMap_iotaMulti {d : ℕ} (v : Fin d → M) :
    exteriorMap m (ιMulti T d v) = ιMulti T' d (m ∘ v) := by
  rw [ιMulti_apply, ιMulti_apply, map_list_prod, List.map_ofFn]
  exact congrArg (fun w ↦ (List.ofFn w).prod) (funext fun i ↦ exteriorMap_iota m (v i))

/-! ## Vectors for a basis -/

variable (a) {κ : Type} [Fintype κ] [LinearOrder κ] (v : κ → M')

/-- `t ↦ Σ a(tᵢ) vᵢ`. -/
def semilinearOfBasis : (κ → T) →ₛₗ[a] M' where
  toFun t := ∑ i, a (t i) • v i
  map_add' s t := by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' r t := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]

@[simp]
lemma semilinearOfBasis_single (i : κ) : semilinearOfBasis a v (Pi.single i 1) = v i := by
  change ∑ j, a ((Pi.single i 1 : κ → T) j) • v j = v i
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, map_zero, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

end Exterior

/-! ## The category of tests -/

variable {k : Type} [CommRing k]

/-- A morphism of tests: an algebra map and a matrix over the target. -/
@[ext]
structure HodgeTest.Hom (X Y : HodgeTest k) where
  ring : X.baseAlg →ₐ[k] Y.baseAlg
  mat : Matrix Y.Index X.Index Y.baseAlg

instance : Category (HodgeTest k) where
  Hom := HodgeTest.Hom
  id X := ⟨AlgHom.id k X.baseAlg, 1⟩
  comp f g := ⟨g.ring.comp f.ring, g.mat * f.mat.map g.ring⟩
  id_comp f := HodgeTest.Hom.ext (AlgHom.ext fun _ ↦ rfl) (by
    change f.mat * (1 : Matrix _ _ _).map f.ring = f.mat
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one])
  comp_id f := HodgeTest.Hom.ext (AlgHom.ext fun _ ↦ rfl) (by
    change 1 * f.mat.map id = f.mat
    rw [Matrix.map_id, Matrix.one_mul])
  assoc f g h := HodgeTest.Hom.ext (AlgHom.ext fun _ ↦ rfl) (by
    change h.mat * (g.mat * f.mat.map g.ring).map h.ring =
      (h.mat * g.mat.map h.ring) * f.mat.map (h.ring.comp g.ring)
    have hmul : (g.mat * f.mat.map g.ring).map h.ring =
        g.mat.map h.ring * (f.mat.map g.ring).map h.ring :=
      Matrix.map_mul (f := h.ring.toRingHom)
    rw [hmul, Matrix.map_map, Matrix.mul_assoc]
    rfl)

variable {P Q R : HodgeTest k}

/-- The semilinear map of a morphism: `v ↦ mat *ᵥ ring(v)`. -/
def HodgeTest.Hom.lin (f : P ⟶ Q) :
    (P.Index → P.baseAlg) →ₛₗ[(f.ring : P.baseAlg →+* Q.baseAlg)] Q.Index → Q.baseAlg where
  toFun v := f.mat *ᵥ (f.ring ∘ v)
  map_add' u v := by
    rw [show ⇑f.ring ∘ (u + v) = f.ring ∘ u + f.ring ∘ v from funext fun i ↦ map_add f.ring _ _,
      Matrix.mulVec_add]
  map_smul' r v := by
    rw [show ⇑f.ring ∘ (r • v) = f.ring r • (⇑f.ring ∘ v) from funext fun i ↦ map_mul f.ring _ _,
      Matrix.mulVec_smul]
    rfl

/-- The columns of the matrix are the images of the basis vectors. -/
lemma HodgeTest.Hom.lin_single (f : P ⟶ Q) (i : P.Index) :
    f.lin (Pi.single i 1) = fun j ↦ f.mat j i := by
  have h : ⇑f.ring ∘ (Pi.single i 1 : P.Index → P.baseAlg) = Pi.single i 1 := by
    funext j
    exact (Pi.apply_single (fun _ ↦ f.ring) (fun _ ↦ map_zero f.ring) i 1 j).trans
      (by rw [map_one])
  change f.mat *ᵥ (⇑f.ring ∘ Pi.single i 1) = _
  rw [h, Matrix.mulVec_single_one]
  rfl

lemma HodgeTest.Hom.lin_id (v : P.Index → P.baseAlg) : (𝟙 P : P ⟶ P).lin v = v :=
  Matrix.one_mulVec v

lemma HodgeTest.Hom.lin_comp (f : P ⟶ Q) (g : Q ⟶ R) (v : P.Index → P.baseAlg) :
    (f ≫ g).lin v = g.lin (f.lin v) := by
  change (g.mat * f.mat.map g.ring) *ᵥ (⇑g.ring ∘ ⇑f.ring ∘ v) =
    g.mat *ᵥ (⇑g.ring ∘ (f.mat *ᵥ (⇑f.ring ∘ v)))
  rw [← Matrix.mulVec_mulVec]
  congr 1
  funext i
  exact (RingHom.map_mulVec g.ring.toRingHom f.mat (f.ring ∘ v) i).symm

/-- Morphisms of tests are equal if the algebra maps and the images of the basis vectors are. -/
lemma HodgeTest.hom_ext {f g : P ⟶ Q} (h_ring : f.ring = g.ring)
    (h_basis : ∀ i : P.Index, f.lin (Pi.single i 1) = g.lin (Pi.single i 1)) : f = g := by
  refine HodgeTest.Hom.ext h_ring (Matrix.ext fun j i ↦ ?_)
  simpa only [HodgeTest.Hom.lin_single] using congrFun (h_basis i) j

/-! ## Functors on tests -/

/-- The algebra of a test. -/
abbrev HodgeTest.base (X : HodgeTest k) : CommAlg k := CommAlgCat.of k X.baseAlg

section WithIndex

variable (κ)

/-- `A ↦ (A, A^κ)`; the matrix of an algebra map is the identity. -/
def HodgeTest.withIndex : CommAlg k ⥤ HodgeTest k where
  obj A := { baseAlg := A, Index := κ }
  map f := ⟨f.hom, 1⟩
  map_id _ := rfl
  map_comp {A B C} f g := HodgeTest.Hom.ext rfl (by
    change (1 : Matrix κ κ C) = 1 * (1 : Matrix κ κ B).map g.hom
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul])

end WithIndex

/-- `(A, M) ↦ A ⊕ M`, the first order Taylor algebra: `M · M = 0`. -/
def HodgeTest.sqZeroExt : HodgeTest k ⥤ CommAlg k where
  obj X := CommAlgCat.of k (TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg))
  map {X Y} f := CommAlgCat.ofHom
    { toFun := fun x ↦ TrivSqZeroExt.inl (f.ring x.fst) + TrivSqZeroExt.inr (f.lin x.snd)
      map_one' := TrivSqZeroExt.ext (by simp) (by simp)
      map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
      map_add' := fun x y ↦ TrivSqZeroExt.ext (by simp) (by simp)
      map_mul' := fun x y ↦ TrivSqZeroExt.ext (by simp)
        (by simp [TrivSqZeroExt.snd_mul, LinearMap.map_smulₛₗ])
      commutes' := fun r ↦ TrivSqZeroExt.ext
        (by simp [TrivSqZeroExt.algebraMap_eq_inl']) (by simp [TrivSqZeroExt.algebraMap_eq_inl']) }
  map_id X := CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ TrivSqZeroExt.ext
    (by change (TrivSqZeroExt.inl ((𝟙 X : X ⟶ X).ring x.fst) +
          TrivSqZeroExt.inr ((𝟙 X : X ⟶ X).lin x.snd)).fst = x.fst
        simp; rfl)
    (by change (TrivSqZeroExt.inl ((𝟙 X : X ⟶ X).ring x.fst) +
          TrivSqZeroExt.inr ((𝟙 X : X ⟶ X).lin x.snd)).snd = x.snd
        simp [HodgeTest.Hom.lin_id])
  map_comp f g := CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ TrivSqZeroExt.ext
    (by change (TrivSqZeroExt.inl ((f ≫ g).ring x.fst) +
            TrivSqZeroExt.inr ((f ≫ g).lin x.snd)).fst =
          (TrivSqZeroExt.inl (g.ring (TrivSqZeroExt.inl (f.ring x.fst) +
              TrivSqZeroExt.inr (f.lin x.snd) : TrivSqZeroExt _ _).fst) +
            TrivSqZeroExt.inr (g.lin (TrivSqZeroExt.inl (f.ring x.fst) +
              TrivSqZeroExt.inr (f.lin x.snd) : TrivSqZeroExt _ _).snd)).fst
        simp; rfl)
    (by change (TrivSqZeroExt.inl ((f ≫ g).ring x.fst) +
            TrivSqZeroExt.inr ((f ≫ g).lin x.snd)).snd =
          (TrivSqZeroExt.inl (g.ring (TrivSqZeroExt.inl (f.ring x.fst) +
              TrivSqZeroExt.inr (f.lin x.snd) : TrivSqZeroExt _ _).fst) +
            TrivSqZeroExt.inr (g.lin (TrivSqZeroExt.inl (f.ring x.fst) +
              TrivSqZeroExt.inr (f.lin x.snd) : TrivSqZeroExt _ _).snd)).snd
        simp [HodgeTest.Hom.lin_comp])

lemma HodgeTest.fst_sqZeroExt_map (f : P ⟶ Q) (x : TrivSqZeroExt P.baseAlg (P.Index → P.baseAlg)) :
    TrivSqZeroExt.fst ((HodgeTest.sqZeroExt.map f).hom x) = f.ring x.fst := by
  change (TrivSqZeroExt.inl (f.ring x.fst) + TrivSqZeroExt.inr (f.lin x.snd) :
    TrivSqZeroExt Q.baseAlg (Q.Index → Q.baseAlg)).fst = _
  simp

lemma HodgeTest.snd_sqZeroExt_map (f : P ⟶ Q) (x : TrivSqZeroExt P.baseAlg (P.Index → P.baseAlg)) :
    TrivSqZeroExt.snd ((HodgeTest.sqZeroExt.map f).hom x) = f.lin x.snd := by
  change (TrivSqZeroExt.inl (f.ring x.fst) + TrivSqZeroExt.inr (f.lin x.snd) :
    TrivSqZeroExt Q.baseAlg (Q.Index → Q.baseAlg)).snd = _
  simp

/-- `(A, M) ↦ ⋀_A M`. -/
def exteriorAlg : HodgeTest k ⥤ AlgCat k where
  obj X := AlgCat.of k (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
  map {X Y} f := AlgCat.ofHom
    { toRingHom := exteriorMap f.lin
      commutes' := fun r ↦ by
        change exteriorMap f.lin (algebraMap k (ExteriorAlgebra X.baseAlg _) r) =
          algebraMap k (ExteriorAlgebra Y.baseAlg _) r
        rw [IsScalarTower.algebraMap_apply k X.baseAlg, exteriorMap_algebraMap,
          IsScalarTower.algebraMap_apply k Y.baseAlg (ExteriorAlgebra Y.baseAlg _) r]
        exact congrArg _ (f.ring.commutes r) }
  map_id X := AlgCat.hom_ext <| AlgHom.ext fun x ↦ by
    change exteriorMap (𝟙 X : X ⟶ X).lin x = x
    induction x using ExteriorAlgebra.induction with
    | algebraMap r => exact exteriorMap_algebraMap _ r
    | ι v => rw [exteriorMap_iota, HodgeTest.Hom.lin_id]
    | mul x y hx hy => rw [map_mul, hx, hy]
    | add x y hx hy => rw [map_add, hx, hy]
  map_comp f g := AlgCat.hom_ext <| AlgHom.ext fun x ↦ by
    change exteriorMap (f ≫ g).lin x = exteriorMap g.lin (exteriorMap f.lin x)
    induction x using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [exteriorMap_algebraMap, exteriorMap_algebraMap, exteriorMap_algebraMap]
      rfl
    | ι v => rw [exteriorMap_iota, exteriorMap_iota, exteriorMap_iota, HodgeTest.Hom.lin_comp]
    | mul x y hx hy => simp only [map_mul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- The coefficient of Hodge cohomology: `(A, M) ↦ ⋀_A M` as abelian groups. -/
abbrev hodgeCoeff : AbFunctor (HodgeTest k) :=
  moduleCoeff (exteriorAlg ⋙ forget₂ (AlgCat k) (ModuleCat k))

/-- Multiplication, as a pairing `F ⊗ F → F` for a functor to algebras. -/
def _root_.CategoryTheory.Functor.mulPairing {C : Type 1} [Category.{0, 1} C] (Φ : C ⥤ AlgCat k) :
    (abTensor.obj (moduleCoeff (Φ ⋙ forget₂ (AlgCat k) (ModuleCat k)))).obj
        (moduleCoeff (Φ ⋙ forget₂ (AlgCat k) (ModuleCat k))) ⟶
      moduleCoeff (Φ ⋙ forget₂ (AlgCat k) (ModuleCat k)) where
  app c := AddCommGrpCat.ofHom
    (TensorProduct.liftAddHom (R := ℤ) (AddMonoidHom.mul (R := ULift.{1} (Φ.obj c)))
      fun r x y ↦ by
        change (r • x) * y = x * (r • y)
        rw [smul_mul_assoc, mul_smul_comm])
  naturality _ _ f := addCommGrp_tensor_hom_ext fun x y ↦
    ULift.down_injective (map_mul (Φ.map f).hom x.down y.down).symm

/-! ## The basis of wedges -/

/-- The wedges `e_s` of standard basis vectors, `s` a set of indices. -/
abbrev HodgeTest.formBasis (c : HodgeTest k) :
    Module.Basis (Finset c.Index) c.baseAlg
      (ExteriorAlgebra c.baseAlg (c.Index → c.baseAlg)) :=
  (Pi.basisFun c.baseAlg c.Index).ExteriorAlgebra

lemma HodgeTest.formBasis_eq_iotaMulti (c : HodgeTest k) (s : Finset c.Index) {n : ℕ}
    (h : s.card = n) :
    c.formBasis s = ιMulti c.baseAlg n fun i ↦ Pi.single (s.orderEmbOfFin h i) 1 := by
  rw [HodgeTest.formBasis, ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun c.baseAlg c.Index) h]
  exact congrArg _ (funext fun i ↦ Pi.basisFun_apply _ _ _)

/-- A morphism that renames basis vectors along an order embedding renames the wedges. -/
lemma exteriorMap_formBasis (f : P ⟶ Q) (j : P.Index ↪o Q.Index)
    (h_basis : ∀ i : P.Index, f.lin (Pi.single i 1) = Pi.single (j i) 1) (s : Finset P.Index) :
    exteriorMap f.lin (P.formBasis s) = Q.formBasis (s.map j.toEmbedding) := by
  have h_card : (s.map j.toEmbedding).card = s.card := Finset.card_map _
  have h_enum := Finset.orderEmbOfFin_unique' h_card
    (f := (s.orderEmbOfFin rfl).trans j)
    fun i ↦ Finset.mem_map_of_mem _ (s.orderEmbOfFin_mem rfl i)
  rw [P.formBasis_eq_iotaMulti s rfl, Q.formBasis_eq_iotaMulti _ h_card, exteriorMap_iotaMulti]
  exact congrArg _ (funext fun i ↦
    (h_basis _).trans (congrArg (fun q ↦ Pi.single q 1) (DFunLike.congr_fun h_enum i)))

variable {A B : CommAlg k} (f : A ⟶ B)

private lemma HodgeTest.withIndex_lin_single (i : κ) :
    ((HodgeTest.withIndex κ).map f).lin (Pi.single i 1) = Pi.single i 1 := by
  rw [HodgeTest.Hom.lin_single]
  funext j
  change (1 : Matrix κ κ B) j i = (Pi.single i 1 : κ → B) j
  rw [Matrix.one_apply, Pi.single_apply]

/-- Base change acts on the coordinates of a form in the basis of wedges. -/
lemma HodgeTest.repr_withIndex_map (x : ExteriorAlgebra A (κ → A)) (s : Finset κ) :
    ((HodgeTest.withIndex κ).obj B).formBasis.repr
        (exteriorMap ((HodgeTest.withIndex κ).map f).lin x) s =
      f.hom (((HodgeTest.withIndex κ).obj A).formBasis.repr x s) := by
  let bA := ((HodgeTest.withIndex κ).obj A).formBasis
  let bB := ((HodgeTest.withIndex κ).obj B).formBasis
  let m := ((HodgeTest.withIndex κ).map f).lin
  have h_form (t : Finset κ) : exteriorMap m (bA t) = bB t := by
    refine (exteriorMap_formBasis ((HodgeTest.withIndex κ).map f) (RelEmbedding.refl _)
      (HodgeTest.withIndex_lin_single f) t).trans (congrArg bB ?_)
    ext i
    simp
  have h_sum : exteriorMap m x = ∑ t : Finset κ, f.hom (bA.repr x t) • bB t := by
    conv_lhs => rw [show x = ∑ t : Finset κ, bA.repr x t • bA t from (bA.sum_repr x).symm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [exteriorMap_smul, h_form]
    rfl
  change bB.repr (exteriorMap m x) s = f.hom (bA.repr x s)
  rw [h_sum]
  exact congrFun (bB.repr_sum_self _) s

/-! ## Projection, Hodge cohomology and scaling -/

/-- `A ⊕ M → A`. -/
abbrev HodgeTest.baseProj (C : HodgeTest k) : HodgeTest.sqZeroExt.obj C ⟶ C.base :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom k C.baseAlg (C.Index → C.baseAlg))

private lemma HodgeTest.sqZeroExt_map_comp_baseProj (g : P ⟶ Q) :
    HodgeTest.sqZeroExt.map g ≫ Q.baseProj = P.baseProj ≫ CommAlgCat.ofHom g.ring :=
  CommAlgCat.hom_ext <| AlgHom.ext fun x ↦ HodgeTest.fst_sqZeroExt_map g x

/-- Hodge cohomology of a rule `N` on `k`-algebras, evaluated on tangent data. -/
abbrev HodgeH (N : AbFunctor (CommAlg k)) (q : ℕ) : Type 1 :=
  H (HodgeTest.sqZeroExt (k := k) ⋙ N) hodgeCoeff q

variable {N N' : AbFunctor (CommAlg k)} {q : ℕ} (t : k)

abbrev HodgeH.map (α : N' ⟶ N) : HodgeH N q →ₗ[k] HodgeH N' q :=
  H.mapₗ (R := k) hodgeCoeff (Functor.whiskerLeft HodgeTest.sqZeroExt α) q

/-- The identity on algebras and `t` times the identity matrix, natural in the test. -/
def HodgeTest.scaleId : 𝟭 (HodgeTest k) ⟶ 𝟭 (HodgeTest k) where
  app X := ⟨AlgHom.id k X.baseAlg, algebraMap k X.baseAlg t • 1⟩
  naturality X Y g := by
    have h (Z : HodgeTest k) (v : Z.Index → Z.baseAlg) :
        (⟨AlgHom.id k Z.baseAlg, algebraMap k Z.baseAlg t • 1⟩ : Z ⟶ Z).lin v =
          algebraMap k Z.baseAlg t • v := by
      change (algebraMap k Z.baseAlg t • (1 : Matrix Z.Index Z.Index Z.baseAlg)) *ᵥ v = _
      rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    refine HodgeTest.hom_ext (AlgHom.ext fun _ ↦ rfl) fun i ↦ ?_
    rw [HodgeTest.Hom.lin_comp, HodgeTest.Hom.lin_comp]
    refine (h Y _).trans (Eq.symm ?_)
    refine (congrArg g.lin (h X _)).trans ?_
    exact (g.lin.map_smulₛₗ _ _).trans (congrArg (· • _) (g.ring.commutes t))

def HodgeTest.scaleModule {C : Type*} [Category C] (F : HodgeTest k ⥤ C) : F ⟶ F :=
  Functor.whiskerRight (HodgeTest.scaleId t) F

/-- The action of `t` on the tangent part of `A ⊕ M`. -/
abbrev HodgeH.scale : HodgeH N q →+ HodgeH N q :=
  H.map hodgeCoeff (HodgeTest.scaleModule t (HodgeTest.sqZeroExt ⋙ N)) q

/-! ## Localisation -/

/-- Maps out of `(A[1/g], κ)` are the maps out of `(A, κ)` that invert `g`. -/
lemma HodgeTest.existsUnique_lift_away (g : A) (h_loc : (Submonoid.powers g).IsLocalizationMap f)
    (Z : HodgeTest k) (φ : (HodgeTest.withIndex κ).obj A ⟶ Z) (hg : IsUnit (φ.ring g)) :
    ∃! y : (HodgeTest.withIndex κ).obj B ⟶ Z, (HodgeTest.withIndex κ).map f ≫ y = φ := by
  letI : Algebra A B := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r ↦ (f.hom.commutes r).symm
  have : IsLocalization.Away g B := ⟨h_loc⟩
  let ψ : B →ₐ[k] Z.baseAlg := IsLocalization.Away.liftAlgHom g (f := (φ.ring : A →ₐ[k] Z.baseAlg)) hg
  -- the matrix of `y` is forced, since the matrix of `f` is the identity
  have hmat (y : (HodgeTest.withIndex κ).obj B ⟶ Z) (i : κ) :
      ((HodgeTest.withIndex κ).map f ≫ y).lin (Pi.single i 1) = y.lin (Pi.single i 1) := by
    rw [HodgeTest.Hom.lin_comp, HodgeTest.withIndex_lin_single]
  let lift : (HodgeTest.withIndex κ).obj B ⟶ Z := ⟨ψ, φ.mat⟩
  have h_lift : (HodgeTest.withIndex κ).map f ≫ lift = φ := by
    refine HodgeTest.hom_ext (AlgHom.ext fun x ↦ IsLocalization.Away.lift_eq g hg x) fun i ↦ ?_
    refine (hmat lift i).trans ?_
    exact (HodgeTest.Hom.lin_single lift i).trans (HodgeTest.Hom.lin_single φ i).symm
  refine ⟨lift, h_lift, fun y hy ↦ HodgeTest.hom_ext ?_ fun i ↦ ?_⟩
  · refine IsLocalization.algHom_ext (Submonoid.powers g) (AlgHom.ext fun x ↦ ?_)
    exact DFunLike.congr_fun (congrArg HodgeTest.Hom.ring (hy.trans h_lift.symm)) x
  · rw [← hmat y, ← hmat lift, hy, h_lift]

/-! ## Change of the ground ring -/

section BaseChange

variable {E : Type} [CommRing E] [Algebra E k]

/-- Restriction of the ground ring on tests; the forms do not change. -/
def HodgeTest.restrictScalars : HodgeTest k ⥤ HodgeTest E where
  obj X := { baseAlg := (restrictAlg E k).obj X.base, Index := X.Index }
  map g := ⟨((restrictAlg E k).map (CommAlgCat.ofHom g.ring)).hom, g.mat⟩
  map_id _ := HodgeTest.Hom.ext (AlgHom.ext fun _ ↦ rfl) rfl
  map_comp _ _ := HodgeTest.Hom.ext (AlgHom.ext fun _ ↦ rfl) rfl

def HodgeTest.baseComparison : Comparison (hodgeCoeff (k := E)) (hodgeCoeff (k := k)) where
  functor := HodgeTest.restrictScalars
  coeffHom :=
    { app := fun X ↦ AddCommGrpCat.ofHom (AddMonoidHom.id ((hodgeCoeff (k := k)).obj X))
      naturality := fun _ _ _ ↦ rfl }

/-- `A ⊕ M` computed before or after forgetting `k`. -/
def HodgeTest.sqZeroExtRestrict :
    HodgeTest.sqZeroExt (k := k) ⋙ restrictAlg E k ⟶
      HodgeTest.restrictScalars ⋙ HodgeTest.sqZeroExt (k := E) where
  app X := CommAlgCat.ofHom
    { toRingHom := RingHom.id (TrivSqZeroExt X.baseAlg (X.Index → X.baseAlg))
      commutes' := fun _ ↦ rfl }
  naturality _ _ _ := CommAlgCat.hom_ext <| AlgHom.ext fun _ ↦ rfl

variable {K K' : AbFunctor (CommAlg E)}

def HodgeH.baseChange : HodgeH K q →+ HodgeH (restrictAlg E k ⋙ K) q :=
  (HodgeTest.baseComparison (k := k) (E := E)).pull (N := HodgeTest.sqZeroExt ⋙ K)
    (Functor.whiskerRight HodgeTest.sqZeroExtRestrict K) q

@[simp]
lemma HodgeH.baseChange_map (α : K' ⟶ K) (x : HodgeH K q) :
    HodgeH.baseChange (k := k) (HodgeH.map α x) =
      HodgeH.map (Functor.whiskerLeft (restrictAlg E k) α) (HodgeH.baseChange (k := k) x) := by
  refine (Comparison.map_pull_eq_pull_map (c := HodgeTest.baseComparison) ?_ q x).symm
  exact NatTrans.ext (funext fun X ↦ (α.naturality _).symm)

end BaseChange

/-! ## The universal tangent point of a chart -/

section Chart

variable {d n : ℕ} {F : AffSys k (Fin n)} (a : EtaleChart d F)

/-- The ring of the chart: polynomials modulo the equations, with `locusPoly` inverted. -/
abbrev EtaleChart.coordAlg : Type :=
  Localization.Away
    (Ideal.Quotient.mk (Ideal.span (F.eqns : Set (MvPolynomial (Fin n) k))) a.locusPoly)

abbrev EtaleChart.coordRing : CommAlg k := CommAlgCat.of k a.coordAlg

/-- The class of a polynomial in the ring of the chart. -/
def EtaleChart.quotientHom : MvPolynomial (Fin n) k →ₐ[k] a.coordAlg :=
  (IsScalarTower.toAlgHom k
    (MvPolynomial (Fin n) k ⧸ Ideal.span (F.eqns : Set (MvPolynomial (Fin n) k))) a.coordAlg).comp
    (Ideal.Quotient.mkₐ k _)

/-- The variables, as a point of the chart over its own ring. -/
def EtaleChart.genericPoint (i : Fin n) : a.coordAlg := a.quotientHom (MvPolynomial.X i)

def EtaleChart.coordinate (i : Fin d) : a.coordAlg := a.genericPoint (a.free i)

lemma EtaleChart.genericPoint_mem : a.Mem a.genericPoint := by
  have h (p : MvPolynomial (Fin n) k) :
      MvPolynomial.aeval a.genericPoint p = a.quotientHom p :=
    (DFunLike.congr_fun (MvPolynomial.aeval_unique a.quotientHom) p).symm
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · rw [h]
    change algebraMap _ a.coordAlg (Ideal.Quotient.mk _ p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hp), map_zero]
  · rw [h]
    exact IsLocalization.Away.algebraMap_isUnit _

section LiftHom

variable {B : Type} [CommRing B] [Algebra k B]

/-- A point of the chart over `B` is a map from the ring of the chart to `B`. -/
def EtaleChart.liftHom (v : Fin n → B) (hv : a.Mem v) : a.coordAlg →ₐ[k] B :=
  have h : Ideal.span (F.eqns : Set (MvPolynomial (Fin n) k)) ≤
      RingHom.ker (MvPolynomial.aeval (R := k) v) := Ideal.span_le.2 fun q hq ↦ hv.1 q hq
  IsLocalization.Away.liftAlgHom
    (Ideal.Quotient.mk (Ideal.span (F.eqns : Set (MvPolynomial (Fin n) k))) a.locusPoly)
    (f := Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) fun _ hp ↦ h hp) hv.2

@[simp]
lemma EtaleChart.liftHom_genericPoint (v : Fin n → B) (hv : a.Mem v) (i : Fin n) :
    a.liftHom v hv (a.genericPoint i) = v i :=
  (IsLocalization.Away.lift_eq _ _ _).trans (MvPolynomial.aeval_X v i)

lemma EtaleChart.coordAlg_hom_ext {φ ψ : a.coordAlg →ₐ[k] B}
    (h : ∀ i, φ (a.genericPoint i) = ψ (a.genericPoint i)) : φ = ψ :=
  IsLocalization.algHom_ext
    (Submonoid.powers
      (Ideal.Quotient.mk (Ideal.span (F.eqns : Set (MvPolynomial (Fin n) k))) a.locusPoly))
    (Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i ↦ h i))

end LiftHom

/-- The test `(R, R^d)`. -/
abbrev EtaleChart.tangentTest : HodgeTest k := { baseAlg := a.coordAlg, Index := Fin d }

/-- Newton step: there is one point over `R ⊕ R^d` reducing to the generic point, whose `i`-th
coordinate has tangent part `eᵢ`. -/
private lemma EtaleChart.existsUnique_univVec :
    ∃! v : Fin n → TrivSqZeroExt a.coordAlg (Fin d → a.coordAlg),
      a.Mem v ∧ (∀ i, (v i).fst = a.genericPoint i) ∧
        ∀ i, v (a.free i) =
          TrivSqZeroExt.inl (a.coordinate i) + TrivSqZeroExt.inr (Pi.single i 1) := by
  refine a.existsUnique_lift (TrivSqZeroExt.fstHom k a.coordAlg (Fin d → a.coordAlg))
    (fun r ↦ ⟨TrivSqZeroExt.inl r, TrivSqZeroExt.fst_inl _ r⟩) (fun x y hx hy ↦ ?_)
    a.genericPoint_mem _ fun i ↦ ?_
  · change x.fst = 0 at hx
    change y.fst = 0 at hy
    exact TrivSqZeroExt.ext (by simp [hx]) (by simp [TrivSqZeroExt.snd_mul, hx, hy])
  · change (TrivSqZeroExt.inl (a.coordinate i) + TrivSqZeroExt.inr (Pi.single i 1) :
      TrivSqZeroExt a.coordAlg (Fin d → a.coordAlg)).fst = _
    simp [EtaleChart.coordinate]

private def EtaleChart.univVec : Fin n → TrivSqZeroExt a.coordAlg (Fin d → a.coordAlg) :=
  a.existsUnique_univVec.exists.choose

private lemma EtaleChart.univVec_spec :
    a.Mem a.univVec ∧ (∀ i, (a.univVec i).fst = a.genericPoint i) ∧
      ∀ i, a.univVec (a.free i) =
        TrivSqZeroExt.inl (a.coordinate i) + TrivSqZeroExt.inr (Pi.single i 1) :=
  a.existsUnique_univVec.exists.choose_spec

/-- The universal point `u : R → R ⊕ R^d`: identity plus the derivative in the coordinates. -/
def EtaleChart.univPoint : a.coordRing ⟶ HodgeTest.sqZeroExt.obj a.tangentTest :=
  CommAlgCat.ofHom (a.liftHom a.univVec a.univVec_spec.1)

lemma EtaleChart.univPoint_genericPoint (i : Fin n) :
    a.univPoint.hom (a.genericPoint i) = a.univVec i :=
  a.liftHom_genericPoint _ _ i

lemma EtaleChart.univPoint_coordinate (i : Fin d) :
    a.univPoint.hom (a.coordinate i) =
      TrivSqZeroExt.inl (a.coordinate i) + TrivSqZeroExt.inr (Pi.single i 1) :=
  (a.univPoint_genericPoint _).trans (a.univVec_spec.2.2 i)

lemma EtaleChart.univPoint_comp_baseProj :
    a.univPoint ≫ a.tangentTest.baseProj = 𝟙 a.coordRing := by
  refine CommAlgCat.hom_ext (a.coordAlg_hom_ext fun i ↦ ?_)
  change TrivSqZeroExt.fst (a.univPoint.hom (a.genericPoint i)) = a.genericPoint i
  rw [a.univPoint_genericPoint]
  exact a.univVec_spec.2.1 i

lemma EtaleChart.leftInverse_fst_univPoint :
    LeftInverse TrivSqZeroExt.fst a.univPoint.hom :=
  fun r ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom a.univPoint_comp_baseProj) r

/-- `(R, R^d)` represents `(A, M) ↦ Hom(R, A ⊕ M)` through `u`: such a map is a map `R → A` and,
for each coordinate, a vector of `M`, that is, a matrix. -/
lemma EtaleChart.bijective_pointMap_univPoint (c : HodgeTest k) :
    Bijective fun x ↦ (pointMap (Y := HodgeTest.sqZeroExt ⋙ reprBy a.coordRing)
      (A := a.tangentTest) (ULift.up a.univPoint)).app c x := by
  let fwd (g : a.tangentTest ⟶ c) : a.coordRing ⟶ HodgeTest.sqZeroExt.obj c :=
    a.univPoint ≫ HodgeTest.sqZeroExt.map g
  let inv (s : a.coordRing ⟶ HodgeTest.sqZeroExt.obj c) : a.tangentTest ⟶ c :=
    ⟨(s ≫ c.baseProj).hom, Matrix.of fun j i ↦
      TrivSqZeroExt.snd (R := c.baseAlg) (M := c.Index → c.baseAlg) (s.hom (a.coordinate i)) j⟩
  have h_base (g : a.tangentTest ⟶ c) : fwd g ≫ c.baseProj = CommAlgCat.ofHom g.ring := by
    simp only [fwd, Category.assoc, HodgeTest.sqZeroExt_map_comp_baseProj]
    rw [← Category.assoc, a.univPoint_comp_baseProj, Category.id_comp]
  have h_left (g : a.tangentTest ⟶ c) : inv (fwd g) = g := by
    refine HodgeTest.Hom.ext (congrArg CommAlgCat.Hom.hom (h_base g))
      (Matrix.ext fun j i ↦ ?_)
    have h : TrivSqZeroExt.snd ((fwd g).hom (a.coordinate i)) = g.lin (Pi.single i 1) := by
      change TrivSqZeroExt.snd ((HodgeTest.sqZeroExt.map g).hom
        (a.univPoint.hom (a.coordinate i))) = _
      rw [HodgeTest.snd_sqZeroExt_map, a.univPoint_coordinate]
      simp
    exact (congrFun h j).trans (congrFun (HodgeTest.Hom.lin_single g i) j)
  have h_right (s : a.coordRing ⟶ HodgeTest.sqZeroExt.obj c) : fwd (inv s) = s := by
    -- both are points of the chart over `A ⊕ M` with the same reduction and coordinates
    have key : (fun i ↦ (fwd (inv s)).hom (a.genericPoint i)) =
        fun i ↦ s.hom (a.genericPoint i) := by
      refine a.lift_unique (TrivSqZeroExt.fstHom k c.baseAlg (c.Index → c.baseAlg))
        (fun r ↦ ⟨TrivSqZeroExt.inl r, TrivSqZeroExt.fst_inl _ r⟩) (fun x y hx hy ↦ ?_)
        (a.genericPoint_mem.map (fwd (inv s)).hom) (a.genericPoint_mem.map s.hom)
        (fun i ↦ ?_) fun i ↦ ?_
      · change x.fst = 0 at hx
        change y.fst = 0 at hy
        exact TrivSqZeroExt.ext (by simp [hx]) (by simp [TrivSqZeroExt.snd_mul, hx, hy])
      · exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (h_base (inv s))) (a.genericPoint i)
      · change (HodgeTest.sqZeroExt.map (inv s)).hom (a.univPoint.hom (a.coordinate i)) =
          s.hom (a.coordinate i)
        rw [a.univPoint_coordinate]
        refine TrivSqZeroExt.ext ?_ ?_
        · rw [HodgeTest.fst_sqZeroExt_map]
          simp
          rfl
        · rw [HodgeTest.snd_sqZeroExt_map]
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
          exact HodgeTest.Hom.lin_single (inv s) i
    exact CommAlgCat.hom_ext (a.coordAlg_hom_ext fun i ↦ congrFun key i)
  exact bijective_iff_has_inverse.2 ⟨fun s ↦ ⟨inv s.down⟩,
    fun g ↦ ULift.down_injective (h_left g.down), fun s ↦ ULift.down_injective (h_right s.down)⟩

/-- The universal point, packaged. -/
lemma EtaleChart.exists_univPoint :
    ∃ u : a.coordRing ⟶ HodgeTest.sqZeroExt.obj a.tangentTest,
      LeftInverse TrivSqZeroExt.fst u.hom ∧
        AllBijective fun c : HodgeTest k ↦ fun x ↦
          (pointMap (Y := HodgeTest.sqZeroExt ⋙ reprBy a.coordRing) (A := a.tangentTest)
            (ULift.up u)).app c x :=
  ⟨a.univPoint, a.leftInverse_fst_univPoint, a.bijective_pointMap_univPoint⟩

end Chart

/-- In characteristic zero the Hodge coefficients are flat over `ℤ` (`k` is flat over `ℤ`). -/
instance {C : Type 1} [Category.{0, 1} C] {k : Type} [Field k] [CharZero k]
    (F : C ⥤ ModuleCat.{0} k) : HasFlatValues (moduleCoeff (k := k) (C := C) F) :=
  ⟨fun c ↦ Module.Flat.trans ℤ k (ULift.{1} (F.obj c))⟩

end New.Variety

end
