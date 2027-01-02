import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.Adelic.Hecke.Basic
import Lib.General.Topology

/-!
# Adelic unitary groups over a CM field: levels, hermitian spaces, lattices and mass

Model. A unitary group is the set of matrices with a prescribed Gram matrix, `gᴴ J g = J`; a level is
a condition on entries (and compactness, openness come from entry conditions). A matrix over the
finite adeles is determined by its components, so an element supported at one place is built by
prescribing its components, and elements supported at different places commute. The mass is a finite
sum of `1/#stabiliser` over classes.
-/

noncomputable section

section SpaceDefs

open NumberField MeasureTheory Measure Matrix GeneralLinearGroup WithZero Filter Valued

namespace New

section Components

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  (w : FinPlace E)

/-! ### Adelic matrices and their local components -/

lemma matrix_ext_evalAt {m n : Type*} {M N : Matrix m n (𝔸f E)}
    (h : ∀ u : FinPlace E, M.map (evalAt u) = N.map (evalAt u)) : M = N := by
  ext i j : 1
  exact RestrictedProduct.ext _ _ fun u ↦ congr_fun (congr_fun (h u) i) j

/-- The component of an adele at the infinite place `v`. -/
@[simps!]
def evalInf (v : InfinitePlace E) : 𝔸 E →+* ℂ :=
  (Pi.evalRingHom (fun _ ↦ ℂ) v).comp (RingHom.fst _ _)

lemma matrix_ext_𝔸 {m n : Type*} {M N : Matrix m n (𝔸 E)}
    (h_inf : ∀ v : InfinitePlace E, M.map (evalInf v) = N.map (evalInf v))
    (h_fin : M.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) =
      N.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E))) : M = N := by
  ext i j : 1
  refine Prod.ext (funext fun v ↦ ?_) ?_
  · exact congr_fun (congr_fun (h_inf v) i) j
  · exact congr_fun (congr_fun h_fin i) j

/-- The finite adelic matrix with component `M` at `w` and `1` at every other place. -/
def placeMatrix (M : Matrix n n (LocField w)) : Matrix n n (𝔸f E) :=
  M.map (singleAdele w) + diagonal fun _ ↦ idem ({w}ᶜ : Set (FinPlace E))

lemma map_evalAt_placeMatrix_same (M : Matrix n n (LocField w)) :
    (placeMatrix w M).map (evalAt w) = M := by
  ext i j : 1
  change singleAdele w (M i j) w +
    (diagonal (fun _ : n ↦ idem ({w}ᶜ : Set (FinPlace E))) i j) w = M i j
  have h : idem ({w}ᶜ : Set (FinPlace E)) w = 0 := idem_of_notMem (by simp)
  rw [singleAdele_same, diagonal_apply]
  split <;> simp [h]

lemma map_evalAt_placeMatrix_of_ne {u w : FinPlace E} (huw : u ≠ w) (M : Matrix n n (LocField w)) :
    (placeMatrix w M).map (evalAt u) = 1 := by
  ext i j : 1
  change singleAdele w (M i j) u +
    (diagonal (fun _ : n ↦ idem ({w}ᶜ : Set (FinPlace E))) i j) u = (1 : Matrix n n (LocField u)) i j
  have h : idem ({w}ᶜ : Set (FinPlace E)) u = 1 := idem_of_mem (by simpa using huw)
  rw [singleAdele_of_ne huw, zero_add, diagonal_apply, one_apply]
  split <;> simp [h]

/-- The homomorphism sending `g ∈ GL_n(E_w)` to the element of `GL_n(𝔸_f)` with component `g` at
`w` and `1` elsewhere. -/
def singleGL : GL n (LocField w) →* GL n (𝔸f E) :=
  Units.map
    { toFun := placeMatrix w
      map_one' := matrix_ext_evalAt fun u ↦ by
        rw [Matrix.map_one (evalAt u) (map_zero _) (map_one _)]
        rcases eq_or_ne u w with rfl | hu
        · rw [map_evalAt_placeMatrix_same]
        · rw [map_evalAt_placeMatrix_of_ne hu]
      map_mul' := fun a b ↦ matrix_ext_evalAt fun u ↦ by
        rw [Matrix.map_mul]
        rcases eq_or_ne u w with rfl | hu
        · simp only [map_evalAt_placeMatrix_same]
        · simp only [map_evalAt_placeMatrix_of_ne hu, one_mul] }

@[simp]
lemma evalAt_singleGL (g : GL n (LocField w)) :
    (singleGL w g : GL n (𝔸f E)).map (evalAt w) = g :=
  Units.ext (map_evalAt_placeMatrix_same w g.val)

@[simp]
lemma evalAt_singleGL_of_ne {u w : FinPlace E} (h : u ≠ w) (g : GL n (LocField w)) :
    (singleGL w g).map (evalAt u) = 1 :=
  Units.ext (map_evalAt_placeMatrix_of_ne h g.val)

lemma GL_ext_evalAt {a b : GL n (𝔸f E)}
    (h : ∀ u : FinPlace E, a.map (evalAt u) = b.map (evalAt u)) : a = b :=
  Units.ext <| matrix_ext_evalAt fun u ↦ congrArg Units.val (h u)

variable {R : Type _} [CommRing R] {O : Subring R}

/-! ### Topology of integral and congruence subgroups -/

lemma units_matrix_eq_intGL : (O.matrix (n := n)).units = intGL n O := by
  ext g
  exact Iff.rfl

lemma isOpen_intGL [TopologicalSpace R] (h : IsOpen (O : Set R)) : (intGL n O).IsOpen := by
  have h_eq : (intGL n O : Set (GL n R)) =
      (⋂ i, ⋂ j, (fun g : GL n R ↦ g.val i j) ⁻¹' O) ∩
        ⋂ i, ⋂ j, (fun g : GL n R ↦ (g⁻¹).val i j) ⁻¹' O := by
    ext g
    simp only [SetLike.mem_coe, mem_intGL, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
  change IsOpen (intGL n O : Set (GL n R))
  rw [h_eq]
  refine IsOpen.inter ?_ ?_ <;> refine isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ h.preimage ?_
  · exact Units.continuous_val.matrix_elem i j
  · exact Units.continuous_coe_inv.matrix_elem i j

variable [TopologicalSpace R] [IsTopologicalRing R]

lemma isCompact_intGL [T2Space R] (h : IsCompact (O : Set R)) :
    IsCompact (intGL n O : Set (GL n R)) := by
  let K : Set (Matrix n n R) :=
    Set.pi Set.univ fun _ : n ↦ Set.pi Set.univ fun _ : n ↦ (O : Set R)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ h
  have h_mem (M : Matrix n n R) : M ∈ K ↔ ∀ i j, M i j ∈ O :=
    ⟨fun hM i j ↦ hM i trivial j trivial, fun hM i _ j _ ↦ hM i j⟩
  have h_eq : (intGL n O : Set (GL n R)) =
      Units.embedProduct (Matrix n n R) ⁻¹' (K ×ˢ (MulOpposite.op '' K)) := by
    ext g
    rw [Set.mem_preimage, Set.mem_prod, Units.embedProduct_apply,
      MulOpposite.op_injective.mem_set_image, h_mem, h_mem]
    exact mem_intGL
  rw [h_eq]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hK.prod (hK.image MulOpposite.continuous_op))

lemma isOpen_congruenceGL {m : Type*} {e : m → n} [Finite m] {M : Submodule O R}
    (hO : IsOpen (O : Set R)) (hM : IsOpen (M : Set R)) : (congruenceGL M e).IsOpen := by
  have h_eq : (congruenceGL M e : Set (GL n R)) = (intGL n O : Set (GL n R)) ∩
      ⋂ i, ⋂ j, (fun g : GL n R ↦ (g.val - 1) (e i) j) ⁻¹' M := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    exact Iff.rfl
  change IsOpen (congruenceGL M e : Set (GL n R))
  rw [h_eq]
  refine (isOpen_intGL hO).inter (isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ hM.preimage ?_)
  exact (Units.continuous_val.sub continuous_const).matrix_elem (e i) j

/-- Principal congruence subgroups of levels shrinking to `0` shrink to `1`: both `g - 1` and
`g⁻¹ - 1` have entries in the level. -/
lemma eventually_congruenceGL_subset {ι : Type*} {l : Filter ι} {s : Set (GL n R)}
    {M : ι → Submodule O R} (h_small : Tendsto (fun i : ι ↦ (M i : Set R)) l (nhds 0).smallSets)
    (hs : s ∈ nhds (1 : GL n R)) :
    ∀ᶠ i : ι in l, ∀ g ∈ congruenceGL (M i) id, g ∈ s := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap, mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  rw [map_one, Prod.one_eq_mk, mem_nhds_prod_iff] at ht
  obtain ⟨A, hA, B, hB, hAB⟩ := ht
  -- a neighbourhood of `1` in the matrices serving for `g` and `g⁻¹`
  let C : Set (Matrix n n R) := A ∩ MulOpposite.op ⁻¹' B
  have hC : C ∈ nhds (1 : Matrix n n R) :=
    inter_mem hA (MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hB)
  have h_cont : Continuous fun f : n × n → R ↦
      (1 : Matrix n n R) + Matrix.of fun a b ↦ f (a, b) :=
    continuous_const.add (continuous_matrix fun a b ↦ continuous_apply (a, b))
  have h_pre : (fun f : n × n → R ↦ (1 : Matrix n n R) + Matrix.of fun a b ↦ f (a, b)) ⁻¹' C ∈
      nhds 0 := by
    refine h_cont.continuousAt.preimage_mem_nhds ?_
    have h_zero : (Matrix.of fun a b : n ↦ (0 : n × n → R) (a, b)) = 0 := rfl
    rwa [h_zero, add_zero]
  rw [nhds_pi, mem_pi'] at h_pre
  obtain ⟨I, T, hT, h_sub⟩ := h_pre
  have hW : (⋂ p, T p) ∈ nhds (0 : R) := iInter_mem.2 fun p ↦ hT p
  filter_upwards [h_small.eventually (eventually_smallSets_subset.2 hW)] with i hi g hg
  have h_in (k : GL n R) (hk : k ∈ congruenceGL (M i) id) : k.val ∈ C := by
    have h := h_sub (a := fun p ↦ (k.val - 1) p.1 p.2)
      (fun p _ ↦ Set.mem_iInter.1 (hi (hk.2 p.1 p.2)) p)
    have h_of : (Matrix.of fun a b ↦ (k.val - 1) a b) = k.val - 1 := rfl
    rwa [Set.mem_preimage, h_of, add_sub_cancel] at h
  exact hts (hAB ⟨(h_in g hg).1, (h_in g⁻¹ (inv_mem hg)).2⟩)

end Components

/-! ### The local and adelic groups -/

section Groups

variable {E : Type*} [Field E] [NumberField E] (n : Type*) [Fintype n] [DecidableEq n]
  (w : FinPlace E)

/-- `GL_n(O_w)`. -/
abbrev localIntGL : Subgroup (GL n (LocField w)) := intGL n (LocInt w).toSubring

/-- The `g ∈ GL_n(E_w)` with `g` and `ϖ g⁻¹` integral and `det g` of valuation `j`. -/
def basicDoubleCoset (j : ℕ) : Set (GL n (LocField w)) :=
  {g : GL n (LocField w) |
    (∀ a b : n, v (g a b) ≤ 1) ∧ (∀ a b : n, v (g⁻¹ a b) ≤ exp 1) ∧ v g.val.det = exp (-↑j)}

variable (E) [IsCMField E]

/-- The finite adelic unitary group `G_f`: `gᴴ g = 1` over `𝔸_f`. -/
@[instance_reducible]
def Gf : Type _ := ↥(U (1 : Matrix n n (𝔸f E)))
  deriving Group, TopologicalSpace, MeasurableSpace, DistribMulAction _ (n → 𝔸f E), PolishSpace,
  CoeOut _ (GL n (𝔸f E)), CoeOut _ (Matrix n n (𝔸f E)), SecondCountableTopology

instance : ContinuousSMul (Gf E n) (n → 𝔸f E) := ⟨.matrix_mulVec (by fun_prop) continuous_snd⟩

variable [IsEmpty n] in
deriving instance Subsingleton for Gf E n

@[simp]
lemma Gf.coe_mul (g k : Gf E n) : (g * k).val = g.val * k.val := rfl

@[simp]
lemma Gf.coe_mul_U (g : Gf E n) (k : U 1) : (g * k).val = g.val * k.val := rfl

@[simp]
lemma Gf.coe_inv (g : Gf E n) : g⁻¹.val = g.val⁻¹ := rfl

@[simp]
lemma Gf.coe_one : (1 : Gf E n).val = 1 := rfl

@[simp]
lemma Gf.subtype_eq_val (g : Gf E n) :
    DFunLike.coe (F := Gf E n →* GL n (𝔸f E)) (U (1 : Matrix n n (𝔸f E))).subtype g = g.val :=
  rfl

@[simp]
lemma Gf.codRestrict_eq_mk {M : Type*} [Monoid M] (f : M →* GL n (𝔸f E))
    (h : ∀ x : M, f x ∈ U (1 : Matrix n n (𝔸f E))) (x : M) :
    DFunLike.coe (F := M →* Gf E n) (f.codRestrict (U (1 : Matrix n n (𝔸f E))) h) x =
      ⟨f x, h x⟩ :=
  rfl

@[ext]
lemma Gf.val_ext {g k : Gf E n} (h : g.val = k.val) : g = k := Subtype.ext h

/-- `K_0 = G_f ∩ GL_n(Ô)`. -/
def stdLevel : Subgroup (Gf E n) := (intGL n (Ô E)).subgroupOf (U 1)

variable {n} (s : n → ℤˣ)

/-- `G_∞`: one copy of `U(diag s)` for each infinite place. -/
abbrev GInf : Type _ := InfinitePlace E → USign s

/-- The adelic unitary group `G = G_∞ × G_f`. -/
abbrev G : Type _ := GInf E s × Gf E n

instance : Coe (Gf E n) (G E s) := ⟨(1, ·)⟩

/-- `diag s` at the infinite places, `1` at the finite ones. -/
def stdForm : Matrix n n (𝔸 E) := diagonal (α := 𝔸 E) fun i ↦ (fun _ ↦ s i, 1)

end Groups

section SplitPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} {w : FinPlace E} (hw : w.IsSplit)

/-- `F` is right invariant under `K ⊆ G_f`. -/
@[simp]
abbrev HasLevel {W : Sort*} {S : Type*} [Membership _ S] (F : G E s → W) (K : S) :=
  ∀ k ∈ K, ∀ g : G E s, F (g * (1, k)) = F g

/-- The `j`-th Hecke operator at `w`. -/
def heckeGL {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
    (π : Representation A (GL n (LocField w)) W) (j : ℕ) : Module.End A W :=
  heckeFun π (localIntGL n w) ((basicDoubleCoset n w j).indicator 1)

/-! ### Conjugate places and split places -/

lemma evalAt_star_eq_conjLoc {u w : FinPlace E} (h : star u = w) (x : 𝔸f E) :
    evalAt w (star x) = conjLoc h (evalAt u x) :=
  adeleMap_apply (starRingEnd E) (star_eq_iff_star_eq.mp h) x

lemma evalAt_star_GL {u w : FinPlace E} (h : star u = w) (g : GL n (𝔸f E)) :
    (GeneralLinearGroup.map (evalAt w) (star g)).val =
      ((GeneralLinearGroup.map (evalAt u) g).val.map (conjLoc h))ᵀ :=
  Matrix.ext fun i j ↦ evalAt_star_eq_conjLoc h (g j i)

@[local simp]
lemma evalAt_star_singleGL {u w : FinPlace E} (h : star u ≠ w) (g : GL n (LocField w)) :
    (star (singleGL w g)).map (evalAt u) = 1 := by
  -- the component at `u` is read from the component at `star u`, which is `1`
  refine Units.ext ?_
  rw [evalAt_star_GL (star_star u), evalAt_singleGL_of_ne h, Units.val_one, Units.val_one,
    Matrix.map_one (conjLoc (star_star u)) (map_zero _) (map_one _), transpose_one]

/-- The homomorphism `G_f → GL_n(E_w)` taking the component at `w`. -/
def Gf.atPlace (w : FinPlace E) : Gf E n →* GL n (LocField w) :=
  MonoidHom.comp (GeneralLinearGroup.map (evalAt w)) (U 1).subtype

/-- At a split place, a matrix supported at `w` commutes with the adjoint of one supported at `w`,
since the latter is supported at `star w`. -/
lemma commute_singleGL_star_singleGL {w : FinPlace E} (hw : w.IsSplit)
    (g k : GL n (LocField w)) : Commute (singleGL w g) (star (singleGL w k)) := by
  refine GL_ext_evalAt fun u ↦ ?_
  rw [map_mul, map_mul]
  rcases eq_or_ne u w with rfl | hu
  · rw [evalAt_star_singleGL hw, mul_one, one_mul]
  · rw [evalAt_singleGL_of_ne hu, one_mul, mul_one]

/-- Unitarity for the identity form, as an identity in `GL_n`. -/
lemma mem_U_one_iff_star_mul {R : Type*} [CommRing R] [StarRing R] {g : GL n R} :
    g ∈ U (1 : Matrix n n R) ↔ star g * g = 1 := by
  rw [mem_U, Matrix.mul_one, Units.ext_iff]
  exact Iff.rfl

lemma singleGL_mul_star_singleGL_inv_mem_U {w : FinPlace E} (hw : w.IsSplit)
    (g : GL n (LocField w)) :
    singleGL w g * star (singleGL w g⁻¹) ∈ U (1 : Matrix n n (𝔸f E)) := by
  have h := commute_singleGL_star_singleGL hw g g
  rw [map_inv, mem_U_one_iff_star_mul]
  set b : GL n (𝔸f E) := singleGL w g
  rw [star_mul, star_star, mul_assoc, ← mul_assoc (star b), ← h.eq, mul_assoc b, ← star_mul,
    inv_mul_cancel, star_one, mul_one, inv_mul_cancel]

/-- At a split place `w`, the homomorphism `GL_n(E_w) → G_f`, `g ↦ b (b⁻¹)ᴴ` with `b` the element
supported at `w`. -/
def ofSplitPlace : GL n (LocField w) →* Gf E n :=
  MonoidHom.mk' (fun g ↦ ⟨singleGL w g * star (singleGL w g⁻¹),
    singleGL_mul_star_singleGL_inv_mem_U hw g⟩) fun g k ↦ Subtype.ext <| by
    change singleGL w (g * k) * star (singleGL w (g * k)⁻¹) =
      (singleGL w g * star (singleGL w g⁻¹)) * (singleGL w k * star (singleGL w k⁻¹))
    rw [_root_.mul_inv_rev, map_mul, map_mul, star_mul]
    exact (commute_singleGL_star_singleGL hw k g⁻¹).mul_mul_mul_comm _ _

@[simp]
lemma atPlace_ofSplitPlace {w : FinPlace E} (hw : w.IsSplit) (g : GL n (LocField w)) :
    (ofSplitPlace hw g).atPlace w = g := by
  change GeneralLinearGroup.map (evalAt w) (singleGL w g * star (singleGL w g⁻¹)) = g
  rw [map_mul, evalAt_singleGL, evalAt_star_singleGL hw, mul_one]

variable (n) (S : Set (FinPlace E))

/-! ### Supports, levels and reductions -/

/-- Apply `f : Ô → S` to the entries of the elements of `K_0`. -/
def stdLevel.map {S : Type*} [CommRing S] (f : Ô E →+* S) : stdLevel E n →* GL n S :=
  (intGL.map f).comp ((U 1).subtype.subgroupComap (intGL n (Ô E)))

/-- Elements with component `1` outside `S ∪ S̄`. -/
def Gf.supportedOn : Subgroup (Gf E n) :=
  ⨅ w : FinPlace E, ⨅ _ : w ∉ S ∧ star w ∉ S, (atPlace (n := n) w).ker

/-- Elements whose component at each `w ∈ S` lies in `K w`. -/
def localLevel (K : (w : FinPlace E) → Subgroup (GL n (LocField w)) := fun w ↦ localIntGL n w) :
    Subgroup (Gf E n) where
  carrier := {g : Gf E n | ∀ w ∈ S, g.atPlace w ∈ K w}
  one_mem' := fun w _ ↦ by rw [map_one]; exact one_mem _
  mul_mem' := fun ha hb w hw ↦ by rw [map_mul]; exact mul_mem (ha w hw) (hb w hw)
  inv_mem' := fun ha w hw ↦ by rw [map_inv]; exact inv_mem (ha w hw)

/-- Elements with component `1` at every place of `S`. -/
def Gf.trivialOn : Subgroup (Gf E n) := ⨅ w ∈ S, (atPlace (n := n) w).ker

end SplitPlaces

section Levels

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {s : n → ℤˣ} (g : G E s) {K : Subgroup (Gf E n)}

/-- Reduction modulo `w` on `K_0`. -/
def stdLevel.reduceAt (w : FinPlace E) : stdLevel E n →* GL n (ResField w) := map n (New.reduceAt w)

lemma mem_localLevel {S : Set (FinPlace E)} {K : (w : FinPlace E) → Subgroup (GL n (LocField w))}
    {g : Gf E n} : g ∈ localLevel n S K ↔ ∀ w ∈ S, g.atPlace w ∈ K w :=
  .rfl

lemma mem_stdLevel {g : Gf E n} : g ∈ stdLevel E n ↔ ∀ i j : n, g.val i j ∈ Ô E := by
  refine ⟨fun h ↦ (mem_intGL.1 h).1, fun h ↦ mem_intGL.2 ⟨h, fun i j ↦ ?_⟩⟩
  -- the inverse of a unitary matrix is its adjoint
  have h_inv : ((g⁻¹ : Gf E n).val : Matrix n n (𝔸f E)) = (g.val : Matrix n n (𝔸f E))ᴴ :=
    U.inv_val_eq_conjTranspose g
  change ((g⁻¹ : Gf E n).val : Matrix n n (𝔸f E)) i j ∈ Ô E
  rw [h_inv]
  exact star_mem_Ô (h j i)

lemma isOpen_stdLevel : (stdLevel E n).IsOpen :=
  (isOpen_intGL isOpen_Ô).preimage continuous_subtype_val

lemma isCompact_stdLevel : IsCompact (stdLevel E n : Set (Gf E n)) :=
  (isClosed_U (1 : Matrix n n (𝔸f E))).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_intGL isCompact_Ô)

/-- A level: an open subgroup of `K_0`. -/
class IsLevel (K : Subgroup (Gf E n)) : Prop where
  /-- K lies in K_0 = `New.stdLevel`. -/
  le : K ≤ stdLevel E n
  /-- K is open. -/
  isOpen : K.IsOpen

instance : IsLevel (stdLevel E n) := ⟨le_rfl, isOpen_stdLevel⟩

/-- The index `[K₀ : K ∩ K₀]` (`0` if infinite). -/
abbrev stdLevelIndex (K : Subgroup (Gf E n)) : ℕ := K.relIndex (stdLevel E n)

/-! ### The adelic group as a group of adelic matrices; compactness and Haar measure -/

/-- Glue components at the infinite places and a finite part into a matrix over `𝔸`. -/
@[simps! apply_val]
def mkAdelicGL : (InfinitePlace E → GL n ℂ) × GL n (𝔸f E) →* GL n (𝔸 E) :=
  MonoidHom.toHomUnits
    { toFun g := of fun i j ↦ (fun v ↦ g.1 v i j, g.2 i j)
      map_one' := by
        refine matrix_ext_𝔸 (fun v ↦ ?_) ?_
        · rw [Matrix.map_one (evalInf v) (map_zero _) (map_one _)]
          rfl
        · rw [Matrix.map_one (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) (map_zero _) (map_one _)]
          rfl
      map_mul' g h := by
        refine matrix_ext_𝔸 (fun v ↦ ?_) ?_
        · rw [Matrix.map_mul]
          rfl
        · rw [Matrix.map_mul]
          rfl }

lemma stdForm_map_evalInf (s : n → ℤˣ) (v : InfinitePlace E) :
    (stdForm E s).map (evalInf v) = signMatrix s := by
  rw [stdForm, signMatrix, diagonal_map (map_zero _)]
  rfl

lemma stdForm_map_snd (s : n → ℤˣ) :
    (stdForm E s).map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) = 1 := by
  rw [stdForm, diagonal_map (map_zero _), ← diagonal_one]
  rfl

/-- `G = G_∞ × G_f` is the unitary group over the adeles of `stdForm`. -/
def G.toUnitary : G E s ≃* U (stdForm E s) where
  toFun g :=
    ⟨mkAdelicGL (fun v ↦ g.1 v, g.2), by
      refine matrix_ext_𝔸 (fun v ↦ ?_) ?_
      · rw [map_conjTranspose_mul_mul (evalInf v) (fun _ ↦ rfl), stdForm_map_evalInf]
        exact (g.1 v).property
      · rw [map_conjTranspose_mul_mul (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) (fun _ ↦ rfl),
          stdForm_map_snd]
        exact g.2.property⟩
  invFun g :=
    (fun v ↦ U.map (evalInf v) (fun _ ↦ rfl) (stdForm_map_evalInf s v) g,
      U.map (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) (fun _ ↦ rfl) (stdForm_map_snd s) g)
  left_inv _ := Prod.ext (funext fun _ ↦ Subtype.ext (Units.ext rfl)) (Subtype.ext (Units.ext rfl))
  right_inv _ := Subtype.ext (Units.ext (matrix_ext_𝔸 (fun _ ↦ rfl) rfl))
  map_mul' g k := Subtype.ext (mkAdelicGL.map_mul (_, g.2.1) (_, k.2.1))

/-- The matrix over the adeles of `g ∈ G`. -/
@[local simp]
def G.adeleMatrix : Matrix n n (𝔸 E) := g.toUnitary.val.val

@[simp]
lemma G.adeleMatrix_fst (g : G E s) (i j : n) (w : InfinitePlace E) :
    (g.adeleMatrix i j).1 w = (g.1 w).val i j :=
  rfl

@[simp]
lemma G.adeleMatrix_snd (g : G E s) (i j : n) : (g.adeleMatrix i j).2 = g.2.val i j := rfl

@[simp]
lemma G.adeleMatrix_one : adeleMatrix (1 : G E s) = 1 := by
  rw [G.adeleMatrix, map_one]
  rfl

@[simp]
lemma G.adeleMatrix_mul (g k : G E s) : (g * k).adeleMatrix = g.adeleMatrix * k.adeleMatrix := by
  simp only [G.adeleMatrix, map_mul]
  rfl

@[fun_prop]
lemma G.continuous_adeleMatrix : Continuous (adeleMatrix : G E s → Matrix n n (𝔸 E)) := by
  refine continuous_matrix fun i j ↦ Continuous.prodMk (continuous_pi fun w ↦ ?_) ?_
  · have h : Continuous fun g : G E s ↦ ((g.1 w).val : GL n ℂ).val :=
      Units.continuous_val.comp
        (continuous_subtype_val.comp ((_root_.continuous_apply w).comp continuous_fst))
    exact h.matrix_elem i j
  · have h : Continuous fun g : G E s ↦ (g.2.val : GL n (𝔸f E)).val :=
      Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd)
    exact h.matrix_elem i j

instance : PolishSpace (GL n (𝔸f E)) where

deriving instance LocallyCompactSpace, BorelSpace, IsTopologicalGroup for Gf E n, G E s

lemma IsLevel.isCompact {K : Subgroup (Gf E n)} [h : IsLevel K] : IsCompact (K : Set (Gf E n)) :=
  isCompact_stdLevel.of_isClosed_subset (K.isClosed_of_isOpen h.isOpen) h.le

instance [h : IsLevel K] : CompactSpace K := isCompact_iff_compactSpace.1 h.isCompact

/-- The Haar measure on `G_f` with `K_0` of mass one. -/
instance : MeasureSpace (Gf E n) where
  volume := haarMeasure ⟨⟨_, isCompact_stdLevel⟩,
    ⟨1, mem_interior.2 ⟨stdLevel E n, subset_rfl, isOpen_stdLevel, one_mem _⟩⟩⟩

instance : (volume (α := Gf E n)).IsHaarMeasure := isHaarMeasure_haarMeasure _

@[simp]
lemma volume_stdLevel : volume (stdLevel E n : Set (Gf E n)) = 1 := haarMeasure_self

end

attribute [local simp] G.adeleMatrix

variable (E : Type*) [Field E] [CMType E] {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-! ### Hermitian spaces with a point -/

/-- A hermitian space with a point: a matrix `J` over `E` and an adelic frame `x` whose Gram matrix
is the standard form. -/
structure Space (n : Type*) [Fintype n] [DecidableEq n] (s : n → ℤˣ) where
  /-- The matrix over `E` of the hermitian form. -/
  J : Matrix n n E
  /-- The point, an invertible adelic matrix. -/
  x : GL n (𝔸 E)
  /-- In the basis `x` the form is `diag s` at the infinite places and `1` at the finite places. -/
  gram_point : x.1ᴴ * J.map toAdele * x.1 = stdForm E s

namespace Space

variable {E} (V : Space E n s)

/-- `g ↦ x g x⁻¹`, from `G` to `U(J)(𝔸)`. -/
def toRatCoords : G E s ≃* U (V.J.map toAdele) := G.toUnitary.trans (U.conj V.x V.gram_point)

/-- `γ ↦ x⁻¹ γ x`, from `U(J)(E)` to `G`. -/
def ratEmbed : U V.J →* G E s :=
  V.toRatCoords.symm.toMonoidHom.comp (U.map toAdele (fun y ↦ (star_toAdele y).symm) rfl)

/-- The finite part of `ratEmbed`. -/
def embFin : U V.J →* Gf E n := (MonoidHom.snd _ _).comp V.ratEmbed

/-- The image of the rational unitary group in `G`. -/
def Γ : Subgroup (G E s) := V.ratEmbed.range

/-- The finite parts of the rational points. -/
abbrev Γf : Subgroup (Gf E n) := V.embFin.range

/-- The adelic vector `x⁻¹ y` of a rational vector `y`. -/
def vecAtPoint : (n → E) →ₛₗ[(toAdele : E →+* 𝔸 E)] n → 𝔸 E where
  toFun y := V.x⁻¹.val *ᵥ (toAdele ∘ y)
  map_add' y z := by
    rw [← mulVec_add]
    exact congrArg _ (funext fun i ↦ map_add toAdele (y i) (z i))
  map_smul' c y := by
    rw [← mulVec_smul]
    exact congrArg _ (funext fun i ↦ map_mul toAdele c (y i))

lemma vecAtPoint_apply (y : n → E) : V.vecAtPoint y = V.x⁻¹.val *ᵥ (toAdele ∘ y) := rfl

/-- The lattice `E^n ∩ x_f Ô^n`. -/
def baseLattice : AddSubgroup (n → E) where
  carrier := {y : n → E | ∀ i : n, (V.vecAtPoint y i).2 ∈ Ô E}
  zero_mem' := fun i ↦ by
    rw [map_zero]
    exact zero_mem (Ô E)
  add_mem' := fun ha hb i ↦ by
    rw [map_add]
    exact add_mem (ha i) (hb i)
  neg_mem' := fun ha i ↦ by
    rw [map_neg]
    exact neg_mem (ha i)

end Space

lemma stdForm_one (n : Type*) [Fintype n] [DecidableEq n] : stdForm E (1 : n → ℤˣ) = 1 := by
  refine (congrArg diagonal (funext fun _ ↦ ?_)).trans diagonal_one
  exact Prod.ext (funext fun _ ↦ by simp) rfl

variable (n)

/-- The definite space with `J = 1` and `x = 1`. -/
@[simps]
def stdSpace : Space E n 1 where
  J := 1
  x := 1
  gram_point := by
    rw [Units.val_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.map_one (toAdele : E →+* 𝔸 E) (map_zero _) (map_one _), stdForm_one]

/-- The mass of the genus of `O_E^l`: `∑ 1/#(Γ ∩ gK_0g⁻¹)` over the classes `Γ g K_0`. -/
def mass (l : ℕ) : ℝ := (classSum (stdSpace E (Fin l)).Γf (stdLevel E (Fin l)) 1 : ℝ)

variable {E n}

/-- The map `U_n(E) → G_f`. -/
abbrev stdEmbFin : U (stdSpace E n).J →* Gf E n := (stdSpace E n).embFin

/-- The image of `U_n(E)` in `G_f`. -/
abbrev stdRatPoints : Subgroup (Gf E n) := (stdSpace E n).Γf

end Levels

end New

end SpaceDefs

/-! ## An element z of a CM field with z − star z invertible -/

namespace New

variable {E : Type*} [Field E] [NumberField E]

lemma exists_isUnit_sub_star [NumberField.IsCMField E] : ∃ z : E, IsUnit (z - star z) := by
  by_contra! h_none
  refine NumberField.IsCMField.complexConj_ne_one E (AlgEquiv.ext fun z ↦ ?_)
  by_contra hz
  exact h_none z (IsUnit.mk0 _ (sub_ne_zero.2 (Ne.symm hz)))

end New

end
