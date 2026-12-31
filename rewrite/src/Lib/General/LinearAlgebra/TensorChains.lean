import Lib.Base

/-!
# Chains of bilinear steps and multi-index arrays

The data of `j` steps is a finitely supported array `c(a₀, …, a_{j-1})` indexed by one basis index
per step. A pure datum is the array `c(a) = ∏ᵢ (coordinate aᵢ of fᵢ)`, and the chain map contracts
the array against the words `b_{j-1}(e_{a_{j-1}}) ⋯ b_0(e_{a_0}) x`.
-/

noncomputable section

/-! ## Composites of chains and the stabiliser of a vector in a finite GL -/

section CompositionChain

variable {R n : Type _} [CommRing R] [Fintype n] [DecidableEq n]

/-- `L (j-1) ∘ ⋯ ∘ L 0`. -/
def New.compUpTo {M : ℕ → Type _} [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module R (M j)]
    (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1)) : ∀ j : ℕ, M 0 →ₗ[R] M j
  | 0 => LinearMap.id
  | j + 1 => L j ∘ₗ compUpTo L j

section

variable {M : ℕ → Type*} [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module R (M j)]
  (L : ∀ j : ℕ, M j →ₗ[R] M (j + 1))

lemma New.compUpTo_zero_apply (x : M 0) : compUpTo L 0 x = x :=
  rfl

lemma New.compUpTo_succ_apply (j : ℕ) (x : M 0) : compUpTo L (j + 1) x = L j (compUpTo L j x) :=
  rfl

end

open Matrix MulAction

/-- A vector with a unit entry `v j` is a column of an invertible matrix: the rank-one
perturbation `1 + (v - e_j) e_jᵀ` has the explicit inverse `1 - v_j⁻¹ (v - e_j) e_jᵀ`. -/
lemma New.exists_GL_smul_single {v : n → R} (hv : ∃ j : n, IsUnit (v j)) (i : n) :
    ∃ g : GL n R, g • Pi.single i 1 = v := by
  obtain ⟨j, hj⟩ := hv
  obtain ⟨c, hc⟩ := hj.exists_right_inv
  set u : n → R := v - Pi.single j 1 with hu
  set N : Matrix n n R := vecMulVec u (Pi.single j 1) with hN
  have hNN : N * N = (v j - 1) • N := by
    rw [hN, vecMulVec_mul_vecMulVec, single_one_dotProduct, vecMulVec_smul]
    simp [hu]
  have h_coef : (1 : R) - c - c * (v j - 1) = 0 := by linear_combination -hc
  have h_inv : (1 + N) * (1 - c • N) = 1 := by
    have h : (1 + N) * (1 - c • N) = 1 + (1 - c - c * (v j - 1)) • N := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hNN]
      module
    rw [h, h_coef, zero_smul, add_zero]
  let A : GL n R := ⟨1 + N, 1 - c • N, h_inv, mul_eq_one_comm.1 h_inv⟩
  refine ⟨A * .swap R i j, ?_⟩
  have h_col : (1 + N) *ᵥ Pi.single j 1 = v := by
    rw [add_mulVec, one_mulVec, hN, vecMulVec_mulVec, single_one_dotProduct, Pi.single_eq_same,
      MulOpposite.op_one, one_smul, hu, add_sub_cancel]
  have h_swap : Matrix.swap R i j *ᵥ Pi.single i 1 = Pi.single j 1 := by
    ext a
    rw [swap_mulVec]
    simp [Function.comp_apply, Pi.single_apply, Equiv.swap_apply_eq_iff]
  change ((1 + N) * Matrix.swap R i j) *ᵥ Pi.single i 1 = v
  rw [← mulVec_mulVec, h_swap, h_col]

/-- The orbit of a nonzero vector is the set of all nonzero vectors. -/
lemma New.index_stabilizer_GL_vector {F : Type*} [Field F] [Finite F] {u : n → F} (hu : u ≠ 0) :
    (stabilizer (GL n F) u).index = Nat.card F ^ Fintype.card n - 1 := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hu
  have h_reach (v : n → F) (hv : v ≠ 0) : ∃ g : GL n F, g • Pi.single j 1 = v := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
    exact exists_GL_smul_single ⟨a, isUnit_iff_ne_zero.2 ha⟩ j
  have h_orbit : orbit (GL n F) u = {0}ᶜ := by
    obtain ⟨g, hg⟩ := h_reach u hu
    ext v
    constructor
    · rintro ⟨h, rfl⟩
      simpa [smul_eq_zero_iff_eq] using hu
    · intro hv
      obtain ⟨h, hh⟩ := h_reach v (by simpa using hv)
      refine ⟨h * g⁻¹, ?_⟩
      change (h * g⁻¹) • u = v
      rw [mul_smul, ← hg, inv_smul_smul, hh]
  rw [index_stabilizer, h_orbit, Set.ncard_compl]
  simp [Nat.card_fun]

end CompositionChain

/-! ## Multi-index arrays and the multilinear chain of maps -/

section TensorChain

open TensorProduct LinearMap Finset

variable (S : ℕ → Type) [∀ j : ℕ, AddCommGroup (S j)] [∀ j : ℕ, Module ℂ (S j)]

/-- The index set of a fixed basis of `S j`. -/
abbrev New.TensorChain.Idx (j : ℕ) : Type := Module.Basis.ofVectorSpaceIndex ℂ (S j)

/-- The fixed basis of `S j`. -/
def New.TensorChain.basis (j : ℕ) : Module.Basis (New.TensorChain.Idx S j) ℂ (S j) :=
  Module.Basis.ofVectorSpace ℂ (S j)

/-- Finitely supported arrays with `j` indices, one per step. -/
abbrev New.TensorChain (j : ℕ) : Type := ((i : Fin j) → New.TensorChain.Idx S i) →₀ ℂ

namespace New.TensorChain

variable {S}
  {M : ℕ → Type*} [∀ j : ℕ, AddCommGroup (M j)] [∀ j : ℕ, Module ℂ (M j)]
  (b : ∀ j : ℕ, S j →ₗ[ℂ] M j →ₗ[ℂ] M (j + 1)) (t : ∀ j : ℕ, S j →ₗ[ℂ] S j) (f : ∀ j : ℕ, S j)

/-- The array with no index and value `c`. -/
def scalar (c : ℂ) : TensorChain S 0 := Finsupp.single (fun i : Fin 0 ↦ i.elim0) c

/-- Outer product with one more index: `(s, z) ↦ ((y, a) ↦ sₐ z(y))`. -/
def tmul (j : ℕ) : S j →ₗ[ℂ] TensorChain S j →ₗ[ℂ] TensorChain S (j + 1) :=
  (basis S j).constr ℂ fun a ↦ Finsupp.lmapDomain ℂ ℂ
    fun y ↦ (Fin.snoc (α := fun i : Fin (j + 1) ↦ Idx S i) y a)

lemma tmul_basis_single (j : ℕ) (a : Idx S j) (y : (i : Fin j) → Idx S i) (c : ℂ) :
    tmul j (basis S j a) (Finsupp.single y c) =
      Finsupp.single (Fin.snoc (α := fun i : Fin (j + 1) ↦ Idx S i) y a) c := by
  rw [tmul, Module.Basis.constr_basis, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma tmul_apply_snoc (j : ℕ) (s : S j) (z : TensorChain S j) (y : (i : Fin j) → Idx S i)
    (a : Idx S j) :
    tmul j s z (Fin.snoc (α := fun i : Fin (j + 1) ↦ Idx S i) y a) =
      (basis S j).repr s a * z y := by
  classical
  have h : (Finsupp.lapply (Fin.snoc (α := fun i : Fin (j + 1) ↦ Idx S i) y a)) ∘ₗ
      (tmul j).flip z = z y • (Finsupp.lapply a ∘ₗ (basis S j).repr.toLinearMap) := by
    refine (basis S j).ext fun a' ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, Finsupp.lapply_apply,
      LinearMap.smul_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, tmul,
      Module.Basis.constr_basis, Finsupp.lmapDomain_apply]
    rcases eq_or_ne a' a with rfl | ha
    · rw [Finsupp.mapDomain_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      intro y₁ y₂ h
      simpa using congrArg Fin.init h
    · rw [Finsupp.mapDomain_notin_range, Finsupp.single_eq_of_ne ha.symm, smul_zero]
      rintro ⟨y', hy'⟩
      exact ha (by simpa using congrFun hy' (Fin.last j))
  have := LinearMap.congr_fun h s
  simpa [mul_comm] using this

/-- Two linear maps on arrays of length `j + 1` agreeing on all outer products are equal. -/
lemma ext_tmul {j : ℕ} {N : Type*} [AddCommGroup N] [Module ℂ N]
    {g h : TensorChain S (j + 1) →ₗ[ℂ] N}
    (H : ∀ (s : S j) (z : TensorChain S j), g (tmul j s z) = h (tmul j s z)) : g = h := by
  refine Finsupp.lhom_ext fun y c ↦ ?_
  have hy : tmul j (basis S j (y (Fin.last j))) (Finsupp.single (Fin.init y) c) =
      Finsupp.single y c := by
    rw [tmul_basis_single]
    exact congrArg (fun w ↦ Finsupp.single w c) (Fin.snoc_init_self y)
  rw [← hy, H]

/-- The word `b_{j-1}(e_{y_{j-1}}) ⋯ b_0(e_{y_0}) x`. -/
def word (x : M 0) : ∀ j : ℕ, ((i : Fin j) → Idx S i) → M j
  | 0, _ => x
  | j + 1, y => b j (basis S j (y (Fin.last j))) (word x j (Fin.init y))

/-- Contraction of an array against the words. -/
def lift (x : M 0) (j : ℕ) : TensorChain S j →ₗ[ℂ] M j :=
  Finsupp.linearCombination ℂ (word b x j)

lemma lift_single (x : M 0) (j : ℕ) (y : (i : Fin j) → Idx S i) (c : ℂ) :
    lift b x j (Finsupp.single y c) = c • word b x j y :=
  Finsupp.linearCombination_single ℂ c y

lemma lift_zero_apply (x : M 0) (c : ℂ) : lift b x 0 (scalar c) = c • x :=
  lift_single b x 0 _ c

lemma lift_succ_tmul (x : M 0) (j : ℕ) (s : S j) (z : TensorChain S j) :
    lift b x (j + 1) (tmul j s z) = b j s (lift b x j z) := by
  have h : (tmul j).compr₂ (lift b x (j + 1)) = (b j).compl₂ (lift b x j) := by
    refine (basis S j).ext fun a ↦ Finsupp.lhom_ext fun y c ↦ ?_
    rw [LinearMap.compr₂_apply, LinearMap.compl₂_apply, tmul_basis_single, lift_single,
      lift_single, map_smul]
    congr 1
    simp only [word, Fin.snoc_last, Fin.init_snoc]
  exact LinearMap.congr_fun₂ h s z

/-- The pure array with factors `f i`. -/
def pure : ∀ j : ℕ, TensorChain S j
  | 0 => scalar 1
  | j + 1 => tmul j (f j) (pure j)

lemma pure_zero : pure f 0 = scalar 1 :=
  rfl

lemma pure_succ (j : ℕ) : pure f (j + 1) = tmul j (f j) (pure f j) :=
  rfl

/-- The entries of a pure array are products of coordinates. -/
lemma pure_apply (j : ℕ) (y : (i : Fin j) → Idx S i) :
    pure f j y = ∏ i : Fin j, (basis S i).repr (f i) (y i) := by
  induction j with
  | zero =>
    have hy : y = fun i : Fin 0 ↦ i.elim0 := funext fun i ↦ i.elim0
    rw [prod_of_isEmpty, pure_zero, scalar, hy, Finsupp.single_eq_same]
  | succ j ih =>
    conv_lhs => rw [← Fin.snoc_init_self y]
    rw [pure_succ, tmul_apply_snoc, ih, Fin.prod_univ_castSucc, mul_comm]
    rfl

/-- Two steps at once. -/
def liftInPairs (i : ℕ) : S (2 * i) ⊗[ℂ] S (2 * i + 1) →ₗ[ℂ] M (2 * i) →ₗ[ℂ] M (2 * (i + 1)) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun s s' ↦ (b (2 * i + 1) s') ∘ₗ (b (2 * i) s))
    (fun s₁ s₂ s' ↦ by ext y; simp) (fun c s s' ↦ by ext y; simp)
    (fun s s₁ s₂ ↦ by ext y; simp) (fun c s s' ↦ by ext y; simp))

@[simp] lemma lift_pure (x : M 0) (j : ℕ) :
    lift b x j (pure f j) = compUpTo (fun i : ℕ ↦ b i (f i)) j x := by
  induction j with
  | zero => rw [pure_zero, lift_zero_apply, one_smul, compUpTo_zero_apply]
  | succ j ih => rw [pure_succ, lift_succ_tmul, ih, compUpTo_succ_apply]

lemma word_sub (x y : M 0) (j : ℕ) (w : (i : Fin j) → Idx S i) :
    word b (x - y) j w = word b x j w - word b y j w := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [word, ih, map_sub]

lemma lift_sub (x y : M 0) (m : ℕ) (s : TensorChain S m) :
    lift b (x - y) m s = lift b x m s - lift b y m s := by
  have h : lift b (x - y) m = lift b x m - lift b y m :=
    Finsupp.lhom_ext fun w c ↦ by
      rw [LinearMap.sub_apply, lift_single, lift_single, lift_single, word_sub, smul_sub]
  exact LinearMap.congr_fun h s

/-- `t (j-1) ⊗ ⋯ ⊗ t 0` on arrays. -/
def map (j : ℕ) : TensorChain S j →ₗ[ℂ] TensorChain S j :=
  lift (M := fun i : ℕ ↦ TensorChain S i) (fun i : ℕ ↦ tmul i ∘ₗ t i) (scalar 1) j

@[simp] lemma map_pure (j : ℕ) : map t j (pure f j) = pure (fun i : ℕ ↦ t i (f i)) j := by
  induction j with
  | zero => exact (lift_zero_apply _ _ 1).trans (one_smul ℂ _)
  | succ j ih =>
    rw [pure_succ, pure_succ, ← ih]
    exact lift_succ_tmul (M := fun i : ℕ ↦ TensorChain S i) _ _ _ _ _

lemma pure_smul {g : ∀ j : ℕ, S j} (c : ℕ → ℂ) (m : ℕ) (hg : ∀ j : ℕ, j < m → g j = c j • f j) :
    pure g m = (∏ j ∈ range m, c j) • pure f m := by
  induction m with
  | zero => rw [prod_range_zero, one_smul, pure_zero, pure_zero]
  | succ m ih =>
    rw [pure_succ, pure_succ, hg m m.lt_succ_self, ih fun j hj ↦ hg j (hj.trans m.lt_succ_self),
      prod_range_succ, map_smul, LinearMap.smul_apply, map_smul, smul_smul, mul_comm]

@[congr] lemma pure_congr {g h : ∀ j : ℕ, S j} {m : ℕ} (hgh : ∀ j : ℕ, j < m → g j = h j) :
    pure g m = pure h m := by
  simpa using pure_smul h (g := g) 1 m (by simpa using hgh)

/-- The pure array of sums is the sum over index tuples of pure arrays. -/
lemma pure_sum {Y : ℕ → Type*} [∀ j : ℕ, Fintype (Y j)] (g : ∀ j : ℕ, Y j → S j) {n : ℕ}
    (F : (∀ i : Fin n, Y i) → ∀ j : ℕ, S j)
    (hF : ∀ (y : ∀ i : Fin n, Y i) (i : Fin n), F y i = g i (y i)) :
    pure (fun j : ℕ ↦ ∑ a : Y j, g j a) n = ∑ y : (∀ i : Fin n, Y i), pure (F y) n := by
  induction n with
  | zero => rw [Fintype.sum_unique, pure_zero, pure_zero]
  | succ n ih =>
    let e : Y n × (∀ i : Fin n, Y i) ≃ ∀ i : Fin (n + 1), Y i := Fin.snocEquiv fun i ↦ Y i
    have h_last (a : Y n) (z : ∀ i : Fin n, Y i) : F (e (a, z)) n = g n a := by
      simpa [e, Fin.snocEquiv] using hF (e (a, z)) (Fin.last n)
    have h_init (a : Y n) :
        pure (fun j : ℕ ↦ ∑ a' : Y j, g j a') n = ∑ z : (∀ i : Fin n, Y i), pure (F (e (a, z))) n :=
      ih _ fun z i ↦ by simpa [e, Fin.snocEquiv] using hF (e (a, z)) i.castSucc
    rw [← e.sum_comp, Fintype.sum_prod_type, pure_succ, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [h_init a, map_sum]
    exact sum_congr rfl fun z _ ↦ by rw [pure_succ, h_last]

lemma liftInPairs_tmul (i : ℕ) (s : S (2 * i)) (s' : S (2 * i + 1)) (y : M (2 * i)) :
    liftInPairs b i (s ⊗ₜ s') y = b (2 * i + 1) s' (b (2 * i) s y) :=
  rfl

lemma compUpTo_liftInPairs_tmul (p : ℕ) (x : M 0) :
    compUpTo (M := fun i : ℕ ↦ M (2 * i))
        (fun i : ℕ ↦ liftInPairs b i (f (2 * i) ⊗ₜ[ℂ] f (2 * i + 1))) p x =
      compUpTo (fun j : ℕ ↦ b j (f j)) (2 * p) x := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [compUpTo_succ_apply, ih, liftInPairs_tmul]
    rfl

/-- The array of `p` double data, unfolded to `2 p` indices. -/
def ofPairs (τ : ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)) (p : ℕ) : TensorChain S (2 * p) :=
  compUpTo (M := fun i : ℕ ↦ TensorChain S (2 * i))
    (fun i : ℕ ↦ liftInPairs (M := fun j : ℕ ↦ TensorChain S j) (fun j : ℕ ↦ tmul j) i (τ i))
    p (scalar 1)

lemma lift_ofPairs (τ : ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)) (p : ℕ) (x : M 0) :
    lift b x (2 * p) (ofPairs τ p) =
      compUpTo (M := fun i : ℕ ↦ M (2 * i)) (fun i : ℕ ↦ liftInPairs b i (τ i)) p x := by
  induction p with
  | zero => exact (lift_zero_apply b x 1).trans (one_smul ℂ x)
  | succ p ih =>
    have h_step (s : S (2 * p) ⊗[ℂ] S (2 * p + 1)) (r : TensorChain S (2 * p)) :
        lift b x (2 * (p + 1)) (liftInPairs (M := fun j : ℕ ↦ TensorChain S j)
            (fun j : ℕ ↦ tmul j) p s r) =
          liftInPairs b p s (lift b x (2 * p) r) := by
      induction s with
      | zero => simp
      | tmul s s' =>
        rw [liftInPairs_tmul, liftInPairs_tmul]
        exact (lift_succ_tmul b x (2 * p + 1) s' _).trans
          (congrArg (b (2 * p + 1) s') (lift_succ_tmul b x (2 * p) s r))
      | add s s' hs hs' => simp [hs, hs']
    rw [compUpTo_succ_apply, ← ih]
    exact h_step (τ p) (ofPairs τ p)

lemma map_ofPairs (τ : ∀ i : ℕ, S (2 * i) ⊗[ℂ] S (2 * i + 1)) (p : ℕ) :
    map t (2 * p) (ofPairs τ p) =
      ofPairs (fun i : ℕ ↦ TensorProduct.map (t (2 * i)) (t (2 * i + 1)) (τ i)) p := by
  have h_pair (i : ℕ) : liftInPairs (M := fun j : ℕ ↦ TensorChain S j)
        (fun j : ℕ ↦ tmul j ∘ₗ t j) i =
      liftInPairs (M := fun j : ℕ ↦ TensorChain S j) (fun j : ℕ ↦ tmul j) i ∘ₗ
        TensorProduct.map (t (2 * i)) (t (2 * i + 1)) :=
    TensorProduct.ext' fun s s' ↦ rfl
  refine (lift_ofPairs (M := fun j : ℕ ↦ TensorChain S j) (fun j : ℕ ↦ tmul j ∘ₗ t j) τ p
    (scalar 1)).trans ?_
  simp only [h_pair, LinearMap.comp_apply, ofPairs]

end New.TensorChain

end TensorChain

/-! ## Linear forms separating the points of a tensor product -/

section TensorSeparation

open LinearMap TensorProduct Module

variable {k U V W : Type*} [AddCommGroup U] [AddCommGroup V]

/-- Write `Z = ∑ⱼ cⱼ ⊗ eⱼ` with `e` a basis of the lattice spanned by the right factors; each
separating form kills every `cⱼ`. -/
lemma New.tensor_eq_zero_of_separating {R : Type*} {ι : Sort*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Module R U] [Module R V] [IsTorsionFree R V] {f : ι → Dual R U}
    (hf : ∀ {a : U}, (∀ i : ι, f i a = 0) → a = 0) (Z : U ⊗[R] V)
    (hZ : ∀ i : ι, lift (lsmul R V ∘ₗ f i) Z = 0) :
    Z = 0 := by
  classical
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset Z
  let L : Submodule R V := Submodule.span R ((T.image Prod.snd : Finset V) : Set V)
  have : Module.Finite R L := Module.Finite.span_of_finite R (Finset.finite_toSet _)
  let e : Basis (Fin (finrank R L)) R L := finBasis R L
  have h_mem (q : T) : q.1.2 ∈ L :=
    Submodule.subset_span (Finset.mem_image_of_mem Prod.snd q.2)
  let v (q : T) : L := ⟨q.1.2, h_mem q⟩
  let c (j : Fin (finrank R L)) : U := ∑ q : T, e.repr (v q) j • q.1.1
  have h_coords (q : T) : q.1.2 = ∑ j, e.repr (v q) j • ((e j : L) : V) := by
    have h := congrArg (fun w : L ↦ (w : V)) (e.sum_repr (v q))
    simpa using h.symm
  have hZc : Z = ∑ j, c j ⊗ₜ[R] ((e j : L) : V) := by
    calc Z = ∑ q : T, q.1.1 ⊗ₜ[R] q.1.2 := by
            rw [hT]; exact (Finset.sum_coe_sort T fun q ↦ q.1 ⊗ₜ[R] q.2).symm
      _ = ∑ q : T, ∑ j, (e.repr (v q) j • q.1.1) ⊗ₜ[R] ((e j : L) : V) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            conv_lhs => rw [h_coords q]
            rw [tmul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ (smul_tmul _ _ _).symm
      _ = ∑ j, c j ⊗ₜ[R] ((e j : L) : V) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (sum_tmul _ _ _).symm
  have h_rel (i : ι) : ∑ j, f i (c j) • e j = 0 := by
    refine Subtype.ext ?_
    have h := hZ i
    rw [hZc, map_sum] at h
    simpa using h
  have hc (j : Fin (finrank R L)) : c j = 0 :=
    hf fun i ↦ Fintype.linearIndependent_iff.1 e.linearIndependent _ (h_rel i) j
  rw [hZc]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hc j, zero_tmul]

end TensorSeparation

end
