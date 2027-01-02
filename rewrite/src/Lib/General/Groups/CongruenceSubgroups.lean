import Lib.Base
import Mathlib

/-!
# Integral, congruence and unitary matrix groups as explicit sets of matrices

Model. Every group here is a set of square matrices cut out by conditions on the entries: entries of
`g` and `g⁻¹` in a subring `O` (`intGL`); in addition `g ≡ 1` modulo `M` on chosen rows
(`congruenceGL`); `gᴴ J g = J` (`U J`). Over `ℤ` the level-`N` group is the kernel of reduction mod
`N`, so its index is bounded by the number of matrices over `ZMod N`. Topology is that of the entries:
`U J` is the zero set of polynomial equations in the entries, and the unitary group of the identity
is closed and bounded.
-/

noncomputable section

attribute [fun_prop] Continuous.mul_const

open Function Matrix MeasureTheory MulOpposite Set Notation Topology Units

/-- Induction on an integer weight over a finite set: descend to a point of least bad weight. -/
lemma Finite.int_weight_induction {ι : Type*} [Finite ι] (w : ι → ℤ) {P : ι → Prop}
    (h_step : ∀ a : ι, (∀ b : ι, w b < w a → P b) → P a) (a : ι) : P a := by
  by_contra ha
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image {x | ¬P x} w (Set.toFinite _) ⟨a, ha⟩
  exact hm (h_step m fun b hb ↦ by_contra fun h ↦ (hmin b h).not_gt hb)

section Reindex

variable {F : Sort*} {α β : Type*} [EquivLike F α β]

lemma New.forall_reindex_equiv (e : F) {p : β → Prop} : (∀ y : β, p y) ↔ ∀ x : α, p (e x) :=
  ⟨fun h x ↦ h _, fun h y ↦ by
    obtain ⟨x, rfl⟩ := EquivLike.surjective e y
    exact h x⟩

lemma New.exists_reindex_equiv (e : F) {p : β → Prop} : (∃ y : β, p y) ↔ ∃ x : α, p (e x) :=
  ⟨fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, rfl⟩ := EquivLike.surjective e y
    exact ⟨x, hy⟩, fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩⟩

lemma New.sum_reindex_equiv [Fintype α] [Fintype β] {M : Type*} [AddCommMonoid M] (e : F)
    (f : β → M) : ∑ i : β, f i = ∑ i : α, f (e i) :=
  (Fintype.sum_bijective e (EquivLike.bijective e) _ _ fun _ ↦ rfl).symm

lemma New.prod_reindex_equiv [Fintype α] [Fintype β] {M : Type*} [CommMonoid M] (e : F)
    (f : β → M) : ∏ i : β, f i = ∏ i : α, f (e i) :=
  (Fintype.prod_bijective e (EquivLike.bijective e) _ _ fun _ ↦ rfl).symm

/-- The four reindexing rules in one statement. -/
lemma New.reindex_equiv (e : F) :
    (∀ {p : β → Prop}, (∀ y : β, p y) ↔ ∀ x : α, p (e x)) ∧
    (∀ {p : β → Prop}, (∃ y : β, p y) ↔ ∃ x : α, p (e x)) ∧
    ∀ [Fintype α] [Fintype β] {M : Type} (f : β → M),
      (∀ [AddCommMonoid M], ∑ i : β, f i = ∑ i : α, f (e i)) ∧
      ∀ [CommMonoid M], ∏ i : β, f i = ∏ i : α, f (e i) :=
  ⟨New.forall_reindex_equiv e, New.exists_reindex_equiv e,
    fun f ↦ ⟨New.sum_reindex_equiv e f, New.prod_reindex_equiv e f⟩⟩

end Reindex

/-! ## Compactness, continuity and integrability -/

variable {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] {s K : Set X} {f : Y → X}

lemma IsCompact.preimage_val (hK : IsCompact K) (hs : IsClosed s := by infer_instance) :
    IsCompact (s ↓∩ K) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
  exact hK.inter_left hs

lemma IsCompact.image_of_continuous (hs : IsCompact s) (f : X → Y)
    (hf : Continuous f := by fun_prop) :
    IsCompact (f '' s : Set Y) := hs.image_of_continuousOn hf.continuousOn

lemma IsOpen.preimage_of_continuous (hs : IsOpen s) (hf : Continuous f := by fun_prop) :
    IsOpen (f ⁻¹' s) := continuous_def.1 hf s hs

lemma IsClosed.preimage_of_continuous (hs : IsClosed s) (hf : Continuous f := by fun_prop) :
    IsClosed (f ⁻¹' s) := continuous_iff_isClosed.1 hf s hs

variable {E : Type _} [NormedAddCommGroup E] [MeasurableSpace X] [OpensMeasurableSpace X]
  {ν : Measure X} [IsFiniteMeasureOnCompacts ν] {f : X → E}

lemma IsCompact.integrableOn [T2Space X] (hK : IsCompact K) (f : X → E)
    (hf : Continuous f := by fun_prop) : IntegrableOn f K ν :=
  ContinuousOn.integrableOn_compact hK hf.continuousOn

lemma HasCompactSupport.integrable (hc : HasCompactSupport f) (hf : Continuous f := by fun_prop) :
    Integrable f ν := Continuous.integrable_of_hasCompactSupport hf hc

lemma New.DiscreteSeries.integrable_of_compactSpace [CompactSpace X] [T2Space X]
    (hf : Continuous f := by fun_prop (disch := simp)) : Integrable f ν := by
  rw [← integrableOn_univ]
  exact hf.continuousOn.integrableOn_compact isCompact_univ

namespace New

section Matrices

variable {m n R S : Type*} [DecidableEq n]

section

variable [Countable m] [Countable n] [Monoid R] [TopologicalSpace R] [ContinuousMul R]
  [PolishSpace R]

instance : PolishSpace Rˣ := by
  have : PolishSpace Rᵐᵒᵖ := opEquiv.symm.polishSpace_induced
  exact isClosedEmbedding_embedProduct.polishSpace

deriving instance PolishSpace for Matrix m n R

variable [MeasurableSpace R] [BorelSpace R]

instance : MeasurableSpace (Matrix m n R) := .pi

instance : BorelSpace Rˣ := by
  borelize Rˣ
  use (continuous_val.measurableEmbedding val_injective).comap_eq

end

section

variable [Countable m] [Countable n] [TopologicalSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] [Finite m] [Finite n] [Countable R] [LocallyCompactSpace R]

deriving instance Countable, LocallyCompactSpace, BorelSpace for Matrix m n R

end

instance [Fintype m] [Fintype n] [MeasureSpace R] : MeasureSpace (Matrix m n R) := .pi

/-! ### Special matrices -/

/-- The `n × m` matrix whose `j`-th column is the basis vector `e_{u j}`. -/
def inclMatrix (R : Type*) [Zero R] [One R] (u : m → n) : Matrix n m R :=
  Matrix.of fun i j ↦ if i = u j then 1 else 0

/-- The diagonal complex matrix of signs. -/
def signMatrix (s : n → ℤˣ) : Matrix n n ℂ := Matrix.diagonal fun i : n ↦ (s i : ℂ)

@[simp]
lemma signMatrix_one : signMatrix (n := n) 1 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [signMatrix, Matrix.one_apply, h]

variable [Fintype n] [CommRing R] [CommRing S] {O : Subring R}

/-- Right multiplication by the inclusion matrix selects columns. -/
lemma mul_inclMatrix {l : Type*} (M : Matrix l n R) (u : m → n) :
    M * inclMatrix R u = M.submatrix id u := by
  ext i j
  simp [inclMatrix, mul_apply]

omit [Fintype n] in
lemma one_map_ringHom (f : R →+* S) : (1 : Matrix n n R).map f = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma signMatrix_mul_self (ε : n → ℤˣ) : signMatrix ε * signMatrix ε = 1 := by
  have h (i : n) : (ε i : ℂ) * (ε i : ℂ) = 1 := by
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  simp only [signMatrix, diagonal_mul_diagonal, h, diagonal_one]

/-- The diagonal matrices with unit entries. -/
def diagGL : (n → Rˣ) →* GL n R where
  toFun t :=
    { val := Matrix.diagonal fun i ↦ (t i : R)
      inv := Matrix.diagonal fun i ↦ ((t i)⁻¹ : Rˣ)
      val_inv := by simp [diagonal_mul_diagonal]
      inv_val := by simp [diagonal_mul_diagonal] }
  map_one' := Units.ext (by simp)
  map_mul' s t := Units.ext (by simp [diagonal_mul_diagonal])

@[simp]
lemma coe_diagGL (t : n → Rˣ) : (diagGL t).val = Matrix.diagonal fun i : n ↦ ↑(t i) := rfl

/-- The transposed invertible matrix. -/
@[simps]
def transposeGL (g : GL n R) : GL n R where
  val := gᵀ
  inv := g⁻¹.1ᵀ
  val_inv := by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one]
  inv_val := by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]

/-- The elementary matrix `1 + a E_ij`, `i ≠ j`. -/
@[simps]
def transvectionGL {i j : n} (h : i ≠ j) (a : R) : GL n R where
  val := transvection i j a
  inv := transvection i j (-a)
  val_inv := by rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero]
  inv_val := by rw [transvection_mul_transvection_same _ _ h, neg_add_cancel, transvection_zero]

/-! ### Integral matrices and congruence subgroups -/

omit [CommRing S] in
/-- A product of matrices with entries in `O` has entries in `O`. -/
lemma mul_entries_mem {A B : Matrix n n R} (hA : ∀ i j, A i j ∈ O) (hB : ∀ i j, B i j ∈ O)
    (i j : n) : (A * B) i j ∈ O := by
  rw [mul_apply]
  exact sum_mem fun l _ ↦ mul_mem (hA i l) (hB l j)

omit [Fintype n] [CommRing S] in
lemma one_entries_mem (i j : n) : (1 : Matrix n n R) i j ∈ O := by
  rw [one_apply]
  split
  exacts [one_mem _, zero_mem _]

/-- `GL_n(O)`: the invertible matrices with all entries of `g` and of `g⁻¹` in `O`. -/
def intGL (n : Type*) [Fintype n] [DecidableEq n] (O : Subring R) : Subgroup (GL n R) where
  carrier := {g | (∀ i j, g.val i j ∈ O) ∧ ∀ i j, (g⁻¹).val i j ∈ O}
  one_mem' := ⟨one_entries_mem, by rw [inv_one]; exact one_entries_mem⟩
  mul_mem' {a b} ha hb := ⟨mul_entries_mem ha.1 hb.1, by
    rw [_root_.mul_inv_rev]; exact mul_entries_mem hb.2 ha.2⟩
  inv_mem' {a} ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

lemma mem_intGL {g : GL n R} :
    g ∈ intGL n O ↔ (∀ i j : n, g i j ∈ O) ∧ ∀ i j : n, g⁻¹ i j ∈ O := Iff.rfl

/-- The matrix over `O` with the entries of `k`. -/
def intGL.toMatrix (k : intGL n O) : Matrix n n O :=
  of fun i j ↦ ⟨((k : GL n R) : Matrix n n R) i j, (mem_intGL.mp k.prop).left i j⟩

@[simp]
lemma intGL.toMatrix_apply (k : intGL n O) (i j : n) :
    toMatrix k i j = ⟨((k : GL n R) : Matrix n n R) i j, (mem_intGL.mp k.prop).left i j⟩ := rfl

lemma intGL.toMatrix_one : toMatrix (1 : intGL n O) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma intGL.toMatrix_mul (a b : intGL n O) : toMatrix (a * b) = toMatrix a * toMatrix b := by
  ext i j
  simp [mul_apply]

/-- Entrywise application of `f : O → S` to integral matrices. -/
def intGL.map (f : O →+* S) : intGL n O →* GL n S :=
  MonoidHom.toHomUnits
    { toFun := fun k ↦ (toMatrix k).map f
      map_one' := by rw [toMatrix_one, one_map_ringHom]
      map_mul' := fun a b ↦ by rw [toMatrix_mul, Matrix.map_mul] }

variable {f : O →+* S} {k : intGL n O}

@[simp]
lemma intGL.map_apply (i j : n) : map f k i j = f (toMatrix k i j) := rfl

lemma intGL.map_eq_one :
    map f k = 1 ↔ ∀ i j : n, f (toMatrix k i j - toMatrix (1 : intGL n O) i j) = 0 := by
  rw [Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [map_sub, sub_eq_zero, toMatrix_one]
  change f (toMatrix k i j) = (1 : Matrix n n S) i j ↔ _
  rw [← one_map_ringHom (n := n) f]
  rfl

@[simp]
lemma mem_span_singleton_iff_exists_mul {a x : R} : x ∈ O ∙ a ↔ ∃ y ∈ O, x = a * y := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, mul_comm _ _⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, mul_comm _ _⟩

/-- The matrices of `GL_n(O)` whose rows `e i` agree with those of `1` modulo `M`. -/
def congruenceGL (M : Submodule O R) (e : m → n) : Subgroup (GL n R) where
  carrier := {g | g ∈ intGL n O ∧ ∀ (i : m) (j : n), (g.val - 1) (e i) j ∈ M}
  one_mem' := ⟨one_mem _, fun i j ↦ by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨mul_mem ha.1 hb.1, fun i j ↦ ?_⟩
    -- `ab - 1 = (a - 1) b + (b - 1)`
    have h : (a * b).val - 1 = (a.val - 1) * b.val + (b.val - 1) := by
      rw [Units.val_mul, sub_mul, one_mul]; abel
    rw [h, Matrix.add_apply, mul_apply]
    refine add_mem (sum_mem fun l _ ↦ ?_) (hb.2 i j)
    rw [mul_comm]
    exact M.smul_mem ⟨b.val l j, (mem_intGL.mp hb.1).1 l j⟩ (ha.2 i l)
  inv_mem' {a} ha := by
    refine ⟨inv_mem ha.1, fun i j ↦ ?_⟩
    -- `a⁻¹ - 1 = -(a - 1) a⁻¹`
    have h : (a⁻¹).val - 1 = -((a.val - 1) * (a⁻¹).val) := by
      rw [sub_mul, one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, neg_sub]
    rw [h, Matrix.neg_apply, mul_apply]
    refine neg_mem (sum_mem fun l _ ↦ ?_)
    rw [mul_comm]
    exact M.smul_mem ⟨(a⁻¹).val l j, (mem_intGL.mp (inv_mem ha.1)).1 l j⟩ (ha.2 i l)

/-! ### The level-`N` subgroup over `ℤ` -/

/-- Reduction of integer matrices mod `N`. -/
def reduceGL (N : ℕ) : GL n ℤ →* GL n (ZMod N) := GeneralLinearGroup.map (Int.castRingHom (ZMod N))

/-- The matrices congruent to `1` mod `N` have index at most the number of matrices mod `N`. -/
lemma index_ker_reduceGL_le (N : ℕ) [NeZero N] :
    (reduceGL (n := n) N).ker.index ≤ Nat.card (GL n (ZMod N)) := by
  rw [Subgroup.index_ker]
  exact Finite.card_subtype_le _

lemma finiteIndex_ker_reduceGL (N : ℕ) [NeZero N] : (reduceGL (n := n) N).ker.FiniteIndex :=
  inferInstance

end Matrices

/-! ### Unitary groups -/

section Unitary

variable {m n R S : Type*} [Fintype n] [CommRing R] [CommRing S] [StarRing R] [StarRing S]

lemma map_conjTranspose_mul_mul (f : R →+* S) (hf : ∀ x : R, f (star x) = star (f x))
    (z B : Matrix n n R) : (zᴴ * B * z).map f = (z.map f)ᴴ * B.map f * z.map f := by
  have h : (z.map f)ᴴ = zᴴ.map f := by
    ext i j
    simp [hf]
  rw [h, Matrix.map_mul, Matrix.map_mul]

/-- Gram matrices compose by congruence. -/
lemma gram_mul {c : Type*} [Fintype m] (X : Matrix n m R) (J : Matrix n n R) (Y : Matrix m c R) :
    (X * Y)ᴴ * J * (X * Y) = Yᴴ * (Xᴴ * J * X) * Y := by
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable [DecidableEq n]

lemma gram_mul_of_gram_eq {J J' J'' : Matrix n n R} {x y : GL n R} (hx : x.valᴴ * J * x = J')
    (hy : y.valᴴ * J' * y = J'') : (x * y).valᴴ * J * (x * y).val = J'' := by
  rw [Units.val_mul, gram_mul, hx, hy]

lemma gram_inv_of_gram_eq {J J' : Matrix n n R} {x : GL n R} (hx : x.valᴴ * J * x = J') :
    x⁻¹.valᴴ * J' * x⁻¹ = J := by
  rw [← hx, ← gram_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

/-- The unitary group of `J`: the solutions of `gᴴ J g = J`. -/
def U (J : Matrix n n R) : Subgroup (GL n R) where
  carrier := {g : GL n R | g.1ᴴ * J * g.1 = J}
  mul_mem' := gram_mul_of_gram_eq
  one_mem' := by
    change (1 : Matrix n n R)ᴴ * J * (1 : Matrix n n R) = J
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  inv_mem' := gram_inv_of_gram_eq

/-- The unitary group of a diagonal matrix of signs. -/
abbrev USign (ε : n → ℤˣ) := U (signMatrix ε)

variable {J : Matrix n n R}

lemma mem_U {g : GL n R} : g ∈ U J ↔ g.valᴴ * J * g = J := .rfl

instance : CoeOut (U J) (Matrix n n R) := ⟨(·.val.val)⟩

namespace U

lemma form_mul_inv_eq (g : U J) : J * ((g⁻¹ : U J) : Matrix n n R) = (g : Matrix n n R)ᴴ * J := by
  have h : (g : Matrix n n R) * ((g⁻¹ : U J) : Matrix n n R) = 1 := g.val.mul_inv
  have h' := congrArg (· * ((g⁻¹ : U J) : Matrix n n R)) (mem_U.mp g.prop)
  beta_reduce at h'
  rw [Matrix.mul_assoc, h, Matrix.mul_one] at h'
  exact h'.symm

lemma coe_inv (hJ : J * J = 1) (g : U J) :
    ((g⁻¹ : U J) : Matrix n n R) = J * (g : Matrix n n R)ᴴ * J := by
  calc ((g⁻¹ : U J) : Matrix n n R) = J * J * ((g⁻¹ : U J) : Matrix n n R) := by
        rw [hJ, Matrix.one_mul]
    _ = J * (g : Matrix n n R)ᴴ * J := by
        rw [Matrix.mul_assoc, form_mul_inv_eq, ← Matrix.mul_assoc]

lemma inv_val_eq_conjTranspose (g : U (1 : Matrix n n R)) :
    ((g⁻¹ : U (1 : Matrix n n R)) : Matrix n n R) = (g : Matrix n n R)ᴴ := by
  rw [coe_inv (Matrix.one_mul 1), Matrix.one_mul, Matrix.mul_one]

lemma gram_invariant (g : U J) {a b : Type*} (A : Matrix n a R) (B : Matrix n b R) :
    ((g : Matrix n n R) * A)ᴴ * J * ((g : Matrix n n R) * B) = Aᴴ * J * B := by
  have h : (g : Matrix n n R)ᴴ * J * (g : Matrix n n R) = J := mem_U.mp g.prop
  conv_rhs => rw [← h]
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma form_mulVec_mulVec (g : U J) (x y : n → R) :
    star (g *ᵥ x) ⬝ᵥ J *ᵥ g *ᵥ y = star x ⬝ᵥ J *ᵥ y := by
  have h : (g : Matrix n n R)ᴴ * J * (g : Matrix n n R) = J := mem_U.mp g.prop
  conv_rhs => rw [← h]
  rw [_root_.star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec]

/-- The element of `U J` given by a matrix preserving the invertible form `J`. -/
@[simps! coe_val]
def of (hJ : IsUnit J) M (h : Mᴴ * J * M = J) : U J :=
  ⟨(isUnit_of_mul_isUnit_right (by rwa [h] : IsUnit (Mᴴ * J * M))).unit, h⟩

/-- Change of ring, entrywise. -/
def map (f : R →+* S) (hf : ∀ x : R, f (star x) = star (f x) := by simp) {J : Matrix n n R}
    {J' : Matrix n n S} (h : J.map f = J' := by simp) : U J →* U J' :=
  ((GeneralLinearGroup.map f).comp (U J).subtype).codRestrict (U J') fun g ↦ by
    have e := congrArg (fun A : Matrix n n R ↦ A.map f) (mem_U.mp g.prop)
    simp only [map_conjTranspose_mul_mul f hf, h] at e
    exact e

/-- A matrix over `R` whose image is unitary for the image form is unitary. -/
lemma mem_range_map {f : R →+* S} (hf_star : ∀ x : R, f (star x) = star (f x))
    (hf_inj : Injective f) {J : Matrix n n R} (hJ : IsUnit J) {J' : Matrix n n S}
    (hJ_map : J.map f = J') {g : U J'} {M : Matrix n n R}
    (hM_map : M.map f = (g : Matrix n n S)) :
    ∃ k : U J, (k : Matrix n n R) = M ∧ map f hf_star hJ_map k = g := by
  have hM : Mᴴ * J * M = J := by
    apply Matrix.map_injective hf_inj
    beta_reduce
    rw [map_conjTranspose_mul_mul f hf_star, hM_map, hJ_map]
    exact mem_U.mp g.prop
  exact ⟨of hJ M hM, rfl, Subtype.ext (Units.ext hM_map)⟩

/-- Change of basis: `U J' ≃ U J` when `xᴴ J x = J'`. -/
@[simps! apply_coe symm_apply_coe]
def conj (x : GL n R) {J} {J' : Matrix n n R} (h : x.1ᴴ * J * x = J') : U J' ≃* U J where
  toFun g := ⟨x * g * x⁻¹, gram_mul_of_gram_eq (gram_mul_of_gram_eq h g.2) (gram_inv_of_gram_eq h)⟩
  invFun g := ⟨x⁻¹ * g * x, gram_mul_of_gram_eq (gram_mul_of_gram_eq (gram_inv_of_gram_eq h) g.2) h⟩
  left_inv g := Subtype.ext (by group)
  right_inv g := Subtype.ext (by group)
  map_mul' g k := Subtype.ext (by
    change x * (g.1 * k.1) * x⁻¹ = x * g.1 * x⁻¹ * (x * k.1 * x⁻¹)
    group)

/-- The determinant of a unitary matrix has `u ū = 1`. -/
def det (hJ : IsUnit J.det) : U J →* unitary R :=
  MonoidHom.mk' (fun g ↦ ⟨(g : Matrix n n R).det, by
    have h := congrArg Matrix.det (mem_U.mp g.prop)
    rw [det_mul, det_mul, det_conjTranspose] at h
    have h1 : star (g : Matrix n n R).det * (g : Matrix n n R).det = 1 := by
      apply hJ.mul_right_cancel
      rw [one_mul]
      linear_combination h
    exact Unitary.mem_iff.2 ⟨h1, by rw [mul_comm]; exact h1⟩⟩)
    fun a b ↦ Subtype.ext (det_mul _ _)

lemma continuous_map {f : R →+* S} [TopologicalSpace R] [TopologicalSpace S]
    (hf_cont : Continuous f := by fun_prop) {hf_star : ∀ x : R, f (star x) = star (f x)}
    {J' : Matrix n n S} {hJ_map : J.map f = J'} :
    Continuous (map f hf_star hJ_map : U J → U J') := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact (Units.continuous_val.comp continuous_subtype_val).matrix_map hf_cont
  · exact (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_map hf_cont

end U

end Unitary

/-! ### Topology of unitary groups -/

section Topology

variable {m n R S : Type*} [DecidableEq n] [Fintype n] [CommRing R] [StarRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [ContinuousStar R]

/-- The solutions of `Mᴴ J M = J` form a closed set of matrices. -/
lemma isClosed_formSet (J : Matrix n n R) [T2Space R] :
    IsClosed {M : Matrix n n R | Mᴴ * J * M = J} :=
  isClosed_eq ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
    continuous_id) continuous_const

lemma isClosed_U (J : Matrix n n R) [T2Space R] : IsClosed (U J : Set (GL n R)) :=
  (isClosed_formSet J).preimage Units.continuous_val

instance (J : Matrix n n R) [T2Space R] [LocallyCompactSpace R] : LocallyCompactSpace (U J) :=
  (isClosed_U J).locallyCompactSpace

instance (J : Matrix n n R) [PolishSpace R] : PolishSpace (U J) := (isClosed_U J).polishSpace

variable {J : Matrix n n R} [T2Space R]

omit [IsTopologicalRing R] [ContinuousStar R] in
/-- A subgroup cut out by prescribing entries is closed. -/
lemma isClosed_of_entries_eq_one {H : Subgroup (U J)} {p : n → n → Prop}
    (hH : ∀ {g : U J}, g ∈ H ↔ ∀ i j : n, p i j → (g : Matrix n n R) i j = (1 : Matrix n n R) i j) :
    IsClosed (H : Set (U J)) := by
  have h : (H : Set (U J)) =
      ⋂ (i) (j) (_ : p i j), {g : U J | (g : Matrix n n R) i j = (1 : Matrix n n R) i j} := by
    ext g
    simp only [SetLike.mem_coe, hH, Set.mem_iInter, Set.mem_setOf_eq]
  rw [h]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq ?_ continuous_const
  exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j

/-- `U J` is homeomorphic to the zero set `{M | Mᴴ J M = J}`: the inverse is `J⁻¹ Mᴴ J`. -/
def U.homeomorphFormSet (hJ : IsUnit J) : U J ≃ₜ {M : Matrix n n R | Mᴴ * J * M = J} :=
  have hd : IsUnit J.det := (isUnit_iff_isUnit_det J).1 hJ
  have left (M : {M : Matrix n n R | Mᴴ * J * M = J}) : J⁻¹ * M.1ᴴ * J * M.1 = 1 := by
    rw [Matrix.mul_assoc J⁻¹, Matrix.mul_assoc J⁻¹, M.2, nonsing_inv_mul _ hd]
  { toFun := fun g ↦ ⟨(g : Matrix n n R), g.2⟩
    invFun := fun M ↦ ⟨⟨M.1, J⁻¹ * M.1ᴴ * J, mul_eq_one_comm.1 (left M), left M⟩, M.2⟩
    left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
    right_inv := fun _ ↦ rfl
    continuous_toFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := by
      refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩) _
      exact (continuous_const.matrix_mul continuous_subtype_val.matrix_conjTranspose).matrix_mul
        continuous_const }

lemma U.isClosedEmbedding_coe (hJ : IsUnit J) :
    IsClosedEmbedding (fun g : U J ↦ (g : Matrix n n R)) :=
  (isClosed_formSet J).isClosedEmbedding_subtypeVal.comp
    (U.homeomorphFormSet hJ).isClosedEmbedding

lemma U_one_mem_unitaryGroup (g : U (1 : Matrix n n ℂ)) :
    (g : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have h := mem_U.mp g.prop
  rwa [Matrix.mul_one] at h

/-- Columns of a unitary matrix are unit vectors, so every entry has modulus at most `1`. -/
lemma norm_entry_le_one_of_U_one (g : U (1 : Matrix n n ℂ)) (i j : n) :
    ‖(g : Matrix n n ℂ) i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary (U_one_mem_unitaryGroup g) i j

instance : CompactSpace (U (1 : Matrix n n ℂ)) := by
  have h_box : IsCompact
      (Set.univ.pi fun _ : n ↦ Set.univ.pi fun _ : n ↦ Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1
  have h := (U.isClosedEmbedding_coe (J := (1 : Matrix n n ℂ)) isUnit_one).isCompact_preimage h_box
  refine isCompact_univ_iff.1 (h.of_isClosed_subset isClosed_univ fun g _ ↦ ?_)
  exact fun i _ j _ ↦ mem_closedBall_zero_iff.2 (norm_entry_le_one_of_U_one g i j)

instance : CompactSpace (U (signMatrix (n := n) 1)) := signMatrix_one.substr inferInstance

instance U.borelSpace {J : Matrix n n ℂ} : BorelSpace (U J) := inferInstance

variable {A : Type*} [Fintype m] [AddGroup A] [TopologicalSpace A] [MeasureSpace A]
  [(volume (α := A)).IsAddHaarMeasure] [SigmaFinite (volume (α := A))] [MeasurableAdd A]

instance : SigmaFinite (volume (α := Matrix m n A)) := Measure.pi.sigmaFinite _

instance isAddHaarMeasure_pi : (volume (α := n → A)).IsAddHaarMeasure where

instance : (volume (α := Matrix m n A)).IsAddHaarMeasure := isAddHaarMeasure_pi

end Topology

end New

end
