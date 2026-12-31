import Lib.General.Algebra.LongExactSequences

/-!
# Cohomology and base change for complexes of matrices

Model: base change of coefficients applies `S → T` to every matrix entry. Over fields the dimension of
`Hⁿ` is `rankₙ - rk dₙ - rk dₙ₋₁`, and matrix rank does not change under field extension; in general,
flat coefficients commute with kernels and images.
-/

namespace New.Variety

open Matrix TensorProduct

variable {S T M : Type} [CommRing S] [CommRing T] [Algebra S T] [AddCommGroup M] [Module S M]

/-- Apply `S → T` entrywise. -/
def MatComplex.baseChange (X : MatComplex S) (φ : S →+* T) : MatComplex T where
  rank := X.rank
  d n := (X.d n).map φ
  d_comp n := by
    have h := congrArg (fun N ↦ N.map φ) (X.d_comp n)
    simpa only [Matrix.map_mul, Matrix.map_zero _ (map_zero φ)] using h

/-- The differential with coefficients in a module `M`. -/
def MatComplex.dM (X : MatComplex S) (M : Type) [AddCommGroup M] [Module S M] (n : ℕ) :
    (Fin (X.rank n) → M) →ₗ[S] (Fin (X.rank (n + 1)) → M) :=
  LinearMap.pi fun i ↦ ∑ j, X.d n i j • LinearMap.proj j

def MatComplex.cyclesM (X : MatComplex S) (M : Type) [AddCommGroup M] [Module S M] (n : ℕ) :
    Submodule S (Fin (X.rank n) → M) := LinearMap.ker (X.dM M n)

/-- `m ⊗ z ↦ (z i • m)ᵢ` on cycles. -/
def baseChangeMap (X : MatComplex S) (M : Type) [AddCommGroup M] [Module S M] (n : ℕ) :
    M ⊗[S] X.cycles n →ₗ[S] X.cyclesM M n :=
  TensorProduct.lift <| LinearMap.mk₂ S
    (fun (m : M) (z : X.cycles n) ↦
      (⟨fun i ↦ z.1 i • m, by
        refine LinearMap.mem_ker.2 (funext fun k ↦ ?_)
        have hz : ∑ j, X.d n k j * z.1 j = 0 := congrFun (LinearMap.mem_ker.1 z.2) k
        simp [MatComplex.dM, smul_smul, ← Finset.sum_smul, hz]⟩ : X.cyclesM M n))
    (fun m m' z ↦ Subtype.ext (funext fun i ↦ by simp [smul_add]))
    (fun c m z ↦ Subtype.ext (funext fun i ↦ by simp [smul_comm c]))
    (fun m z z' ↦ Subtype.ext (funext fun i ↦ by simp [add_smul]))
    (fun c m z ↦ Subtype.ext (funext fun i ↦ by simp [mul_smul]))

@[simp]
lemma baseChangeMap_tmul (X : MatComplex S) (n : ℕ) (m : M) (z : X.cycles n) (i : Fin (X.rank n)) :
    (baseChangeMap X M n (m ⊗ₜ z)).1 i = z.1 i • m := rfl

/-- Flat coefficients commute with the kernel of a matrix. -/
lemma baseChangeMap_bijective_of_flat [Module.Flat S M] (X : MatComplex S) (n : ℕ) :
    Function.Bijective (baseChangeMap X M n) := by
  sorry -- tensor the exact sequence 0 → Zⁿ → S^{rank n} → S^{rank (n+1)} with M

/-- Over a field, a basis of the kernel stays a basis after extension: rank is read from minors. -/
lemma rank_map_of_field {K L : Type*} [Field K] [Field L] (φ : K →+* L) {m n : Type*} [Fintype m]
    [Fintype n] (A : Matrix m n K) : (A.map φ).rank = A.rank := by
  sorry -- the largest nonzero minor: det commutes with φ and φ is injective

/-- Rank–nullity: `dim ker dₙ = rank n - rk dₙ`. -/
lemma finrank_cycles {K : Type*} [Field K] (X : MatComplex K) (n : ℕ) :
    Module.finrank K (X.cycles n) + (X.d n).rank = X.rank n := by
  have h := (X.d n).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h
  rw [add_comm]
  exact h

lemma finrank_cycles_baseChange {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (X : MatComplex K) (n : ℕ) :
    Module.finrank L ((X.baseChange φ).cycles n) = Module.finrank K (X.cycles n) := by
  have h1 := finrank_cycles X n
  have h2 := finrank_cycles (X.baseChange φ) n
  have h3 : ((X.baseChange φ).d n).rank = (X.d n).rank := rank_map_of_field φ (X.d n)
  have h4 : (X.baseChange φ).rank n = X.rank n := rfl
  omega

/-- Adjunction between base change and restriction of algebras. -/
noncomputable def baseChangeTranspose {k S A B : Type*} [CommRing k] [CommRing S] [Algebra k S]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra S B] [IsScalarTower k S B] :
    (A →ₐ[k] B) ≃ (S ⊗[k] A →ₐ[S] B) :=
  (AlgHom.liftEquiv k S A B)

lemma powers_le_comap_powers (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    Submonoid.powers (p : A) ≤ (Submonoid.powers (p : B)).comap f := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n, by simp⟩

end New.Variety
