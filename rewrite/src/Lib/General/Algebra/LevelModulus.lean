import New.Reduction.Data.LevelAndTwists
import Lib.General.Algebra.AdicCompletion

/-!
# Level moduli by the Chinese remainder theorem, residue data and finite Fourier expansion

Model: a place is a degree-one prime `(ℓ, √-d mod ℓ, ζ mod ℓ)`; a modulus is a finite family of places
with exponents, its residue ring is `∏ ℤ/ℓ^e`; an adelic vector at these places is a tuple of `ℓ`-adic
matrices; the translate of the vacuum is a finite Fourier expansion in indicators of residue classes.
The last lemma is about linear recurrences: a relation for all `k > 0` propagates back to `k = 0`.
-/

namespace New

open Matrix Finset

open CharModel (FinPlace)

variable {P : Parameters} {s : ℕ}

/-- Chosen places and twist places, none equal or conjugate to another. -/
structure LevelPlaces (P : Parameters) (s : ℕ) where
  ChosenIndex : Type
  TwistIndex : Type
  [fintypeChosen : Fintype ChosenIndex]
  [fintypeTwist : Fintype TwistIndex]
  chosenPlace : ChosenIndex → FinPlace P s
  twistPlace : TwistIndex → FinPlace P s
  injective : Function.Injective (Sum.elim chosenPlace twistPlace)
  apart : ∀ i j, (Sum.elim chosenPlace twistPlace i).star ≠ Sum.elim chosenPlace twistPlace j

attribute [instance] LevelPlaces.fintypeChosen LevelPlaces.fintypeTwist

/-- A product of prime powers `∏ 𝔭ᵢ^{eᵢ}` prime to its conjugate. -/
structure Modulus (P : Parameters) (s : ℕ) where
  Index : Type
  [fintypeIndex : Fintype Index]
  [decEqIndex : DecidableEq Index]
  place : Index → FinPlace P s
  exp : Index → ℕ
  exp_ne : ∀ i, exp i ≠ 0
  injective : Function.Injective place
  apart : ∀ i j, (place i).star ≠ place j

attribute [instance] Modulus.fintypeIndex Modulus.decEqIndex

namespace Modulus

variable (𝔪 : Modulus P s)

def places : Set (FinPlace P s) := Set.range 𝔪.place

/-- `O/𝔪 ≅ ∏ ℤ/ℓᵢ^{eᵢ}`. -/
abbrev ResidueRing : Type := ∀ i : 𝔪.Index, ZMod ((𝔪.place i).ℓ ^ 𝔪.exp i)

/-- Reduction from `O/𝔪` to the residue field at a place dividing `𝔪`. -/
noncomputable def residue {w : FinPlace P s} (h : w ∈ 𝔪.places) :
    𝔪.ResidueRing →+* ZMod w.ℓ :=
  (ZMod.ringEquivCongr (congrArg FinPlace.ℓ h.choose_spec)).toRingHom.comp
    ((ZMod.castHom (dvd_pow_self _ (𝔪.exp_ne h.choose)) (ZMod (𝔪.place h.choose).ℓ)).comp
      (Pi.evalRingHom _ h.choose))

end Modulus

section LevelModulus

variable (S : LevelPlaces P s)

/-- `M^c Q` if `b`, else `M^c`. -/
def LevelPlaces.levelModulus (c : ℕ) [NeZero c] (b : Bool := true) : Modulus P s :=
  if b then
    { Index := S.ChosenIndex ⊕ S.TwistIndex
      decEqIndex := Classical.decEq _
      place := Sum.elim S.chosenPlace S.twistPlace
      exp := Sum.elim (fun _ ↦ c) fun _ ↦ 1
      exp_ne := by rintro (i | i) <;> simp [NeZero.ne]
      injective := S.injective
      apart := S.apart }
  else
    { Index := S.ChosenIndex
      decEqIndex := Classical.decEq _
      place := S.chosenPlace
      exp := fun _ ↦ c
      exp_ne := fun _ ↦ NeZero.ne c
      injective := fun a b h ↦ Sum.inl_injective (S.injective (a₁ := .inl a) (a₂ := .inl b) h)
      apart := fun i j ↦ S.apart (.inl i) (.inl j) }

lemma Rows.places_levelModulus {c : ℕ} [NeZero c] :
    (S.levelModulus c).places = Set.range (Sum.elim S.chosenPlace S.twistPlace) := by
  simp [LevelPlaces.levelModulus, Modulus.places]

noncomputable abbrev Rows.levelResidueAt {c : ℕ} [NeZero c] (i : S.ChosenIndex ⊕ S.TwistIndex) :
    (S.levelModulus c).ResidueRing →+* ZMod (Sum.elim S.chosenPlace S.twistPlace i).ℓ :=
  (S.levelModulus c).residue ((Rows.places_levelModulus S).ge ⟨i, rfl⟩)

/-- Chinese remainder: matrices over `O/𝔪` with all exponents `1` are their residues. -/
lemma Modulus.matrix_eq_iff_map_modulusResidue_eq (𝔪 : Modulus P s) (h1 : ∀ i, 𝔪.exp i = 1)
    {a b : Type*} {x y : Matrix a b 𝔪.ResidueRing} :
    x = y ↔ ∀ i, x.map (𝔪.residue (w := 𝔪.place i) ⟨i, rfl⟩)
      = y.map (𝔪.residue (w := 𝔪.place i) ⟨i, rfl⟩) := by
  sorry -- with exponent 1 the i-th residue map is the i-th projection of the product

end LevelModulus

/-! ## Residue data and translates of the vacuum -/

section ResidueData

variable {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (w : ι → FinPlace P s)

instance (v : FinPlace P s) : Fact v.ℓ.Prime := ⟨v.prime⟩

open Classical in
/-- `f` of the reductions on integral matrices, `0` elsewhere. -/
noncomputable def padicResidueDatum (f : (∀ i, Matrix n' n (ZMod (w i).ℓ)) → ℂ)
    (x : ∀ i, Matrix n' n ℚ_[(w i).ℓ]) : ℂ :=
  if h : ∀ i a b, ‖x i a b‖ ≤ 1 then
    f fun i ↦ Matrix.of fun a b ↦ PadicInt.toZMod (⟨x i a b, h i a b⟩ : ℤ_[(w i).ℓ])
  else 0

/-- Locally constant with compact support: it depends only on residues and vanishes off `ℤ_ℓ`. -/
lemma isSchwartzBruhat_padicResidueDatum (f : (∀ i, Matrix n' n (ZMod (w i).ℓ)) → ℂ) :
    IsLocallyConstant (padicResidueDatum w f) ∧ HasCompactSupport (padicResidueDatum w f) := by
  sorry -- constant on cosets of the open compact ∏ ℓ·ℤ_ℓ; supported on ∏ ℤ_ℓ

/-- Translate of the vacuum by `x/N`: its character `y ↦ e(x·y/N)` is the combination of the
indicators of the classes `y ≡ T`, with the character values as coefficients. -/
lemma exists_rho_finVec_vacElem_eq_sum_modDatum {N : ℕ} [NeZero N] {m : Type} [Fintype m]
    [DecidableEq m] (x y : m → ZMod N) :
    ZMod.stdAddChar (x ⬝ᵥ y)
      = ∑ T : m → ZMod N, ZMod.stdAddChar (x ⬝ᵥ T) * (if y = T then (1 : ℂ) else 0) := by
  simp

end ResidueData

/-! ## Back-propagation of a linear recurrence -/

section PositiveDegreeDescent

open Polynomial

/-- If `∏(T - aᵢ) = 0` with `aᵢ ≠ 0` and `∏(S T^k - αᵢ aᵢ^k) = 0` for all `k > 0`, then
`∏(S - αᵢ) = 0`: the left side as a function of `k` is `L(M^k E)` for an invertible matrix `M`
(a tensor product of companion matrices), and Cayley–Hamilton runs the recurrence down to `k = 0`. -/
lemma GaloisRep.aeval_prod_eq_zero_of_mul_pow {K Z : Type*} {n : ℕ} [Field K] [Ring Z]
    [Algebra K Z] {α a : Fin n → K} (S T : Z) (hT : aeval T (∏ i : Fin n, (X - C (a i))) = 0)
    (ha : ∀ i : Fin n, a i ≠ 0)
    (hST : ∀ k > (0 : ℕ), aeval (S * T ^ k) (∏ i : Fin n, (X - C (α i * a i ^ k))) = 0) :
    aeval S (∏ i : Fin n, (X - C (α i))) = 0 := by
  classical
  set q : K[X] := ∏ i, (X - C (a i)) with hq
  have hqm : q.Monic := monic_prod_X_sub_C a univ
  let pb := AdjoinRoot.powerBasis' hqm
  let r : AdjoinRoot q := AdjoinRoot.root q
  have hr : IsUnit r := by
    have h0 : q.coeff 0 ≠ 0 := by simp [hq, coeff_zero_prod, prod_eq_zero_iff, ha]
    have hd : r ∣ AdjoinRoot.mk q (C (q.coeff 0)) := by
      have := map_dvd (AdjoinRoot.mk q) (X_dvd_sub_C (p := q))
      rw [map_sub, AdjoinRoot.mk_self, zero_sub, dvd_neg] at this
      exact this
    exact isUnit_of_dvd_unit hd ((h0.isUnit.map C).map (AdjoinRoot.mk q))
  let C₀ := Algebra.leftMulMatrix pb.basis r
  have hC : IsUnit C₀ := hr.map (Algebra.leftMulMatrix pb.basis)
  let ev : AdjoinRoot q →ₐ[K] Z := Ideal.Quotient.liftₐ (Ideal.span {q}) (aeval T) (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
    rw [map_mul, hT, zero_mul])
  have hev : ev r = T := aeval_X T
  let σ := Fin pb.dim ⊕ Unit
  let D : Fin n → Matrix σ σ K := fun i ↦ fromBlocks C₀ 0 0 (a i • 1)
  let e : σ → K := Sum.elim (pb.basis.repr 1) fun _ ↦ 1
  let V : Fin n → σ → Z := fun i ↦
    Sum.elim (fun x ↦ S * ev (pb.basis x)) fun _ ↦ -algebraMap K Z (α i)
  have hfactor : ∀ (i : Fin n) (k : ℕ),
      ∑ y : σ, ((D i ^ k) *ᵥ e) y • V i y = S * T ^ k - algebraMap K Z (α i * a i ^ k) := by
    intro i k
    sorry -- D^k is block diagonal; the first block gives the coordinates of r^k, so ∑ = S·ev(r^k) - α a^k
  let M : Matrix (Fin n → σ) (Fin n → σ) K := of fun s t ↦ ∏ i, D i (s i) (t i)
  let E : (Fin n → σ) → K := fun s ↦ ∏ i, e (s i)
  have hMpow : ∀ (k : ℕ) (s t), (M ^ k) s t = ∏ i, (D i ^ k) (s i) (t i) := by
    intro k
    induction k with
    | zero =>
      intro s t
      simp [Matrix.one_apply, Finset.prod_boole, funext_iff]
    | succ k ih =>
      intro s t
      simp only [pow_succ, mul_apply, ih, M, of_apply, ← prod_mul_distrib]
      exact (Fintype.prod_sum fun i y ↦ (D i ^ k) (s i) y * D i y (t i)).symm
  have hM : IsUnit M.det := by
    sorry -- M is the Kronecker product of the invertible D i; its inverse is the product of the inverses
  let L : ((Fin n → σ) → K) →ₗ[K] Z :=
    Fintype.linearCombination K fun s ↦ (List.ofFn fun i ↦ V i (s i)).prod
  have hF : ∀ k : ℕ, L ((M ^ k) *ᵥ E)
      = aeval (S * T ^ k) (∏ i : Fin n, (X - C (α i * a i ^ k))) := by
    intro k
    have hvec : ∀ s, ((M ^ k) *ᵥ E) s = ∏ i, ((D i ^ k) *ᵥ e) (s i) := by
      intro s
      simp only [mulVec, dotProduct, hMpow, E, ← prod_mul_distrib]
      exact (Fintype.prod_sum fun i y ↦ (D i ^ k) (s i) y * e y).symm
    have hprod : aeval (S * T ^ k) (∏ i : Fin n, (X - C (α i * a i ^ k)))
        = MultilinearMap.mkPiAlgebraFin K n Z
            (fun i ↦ ∑ y : σ, ((D i ^ k) *ᵥ e) y • V i y) := by
      simp_rw [hfactor]
      rw [← List.prod_ofFn, map_list_prod, List.map_ofFn, MultilinearMap.mkPiAlgebraFin_apply]
      simp [Function.comp_def, map_pow]
    rw [hprod, MultilinearMap.map_sum]
    simp only [L, Fintype.linearCombination_apply, hvec]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply]
  have hCH : ∑ j ∈ range (M.charpoly.natDegree + 1), M.charpoly.coeff j • L ((M ^ j) *ᵥ E) = 0 := by
    have h := aeval_self_charpoly M
    rw [aeval_eq_sum_range] at h
    have := congrArg (fun N : Matrix (Fin n → σ) (Fin n → σ) K ↦ L (N *ᵥ E)) h
    simpa [sum_mulVec, smul_mulVec, map_sum, map_smul] using this
  have h0 : M.charpoly.coeff 0 ≠ 0 := fun h ↦ by
    rw [det_eq_sign_charpoly_coeff, h, mul_zero] at hM
    exact not_isUnit_zero hM
  rw [sum_range_succ'] at hCH
  have hzero : ∀ j, L ((M ^ (j + 1)) *ᵥ E) = 0 := fun j ↦ by rw [hF, hST _ j.succ_pos]
  simp only [hzero, smul_zero, sum_const_zero, zero_add, hF 0, pow_zero, mul_one] at hCH
  exact (smul_eq_zero.1 hCH).resolve_left h0

/-- The same for a ring map `g` from a field into a ring, with `S`, `T` commuting with its image. -/
lemma GaloisRep.eval₂_prod_eq_zero_of_mul_pow {K A : Type*} {n : ℕ} [Field K] [Ring A]
    {g : K →+* A} {α a : Fin n → K} {S T : A} (hS_comm : ∀ c : K, Commute (g c) S)
    (hT_comm : ∀ c : K, Commute (g c) T) (hT : (∏ i : Fin n, (X - C (a i))).eval₂ g T = 0)
    (ha : ∀ i : Fin n, a i ≠ 0)
    (hST : ∀ k > (0 : ℕ), (∏ i : Fin n, (X - C (α i * a i ^ k))).eval₂ g (S * T ^ k) = 0) :
    (∏ i : Fin n, (X - C (α i))).eval₂ g S = 0 := by
  let Z : Subring A := Subring.centralizer (Set.range g)
  let S' : Z := ⟨S, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hS_comm)⟩
  let T' : Z := ⟨T, Subring.mem_centralizer_iff.2 (Set.forall_mem_range.2 hT_comm)⟩
  have hmem (x : K) : g x ∈ Z := by
    simp +contextual [Z, Subring.mem_centralizer_iff, ← map_mul, mul_comm]
  let : Algebra K Z := (g.codRestrict Z hmem).toAlgebra' fun c x ↦
    Subtype.ext (Subring.mem_centralizer_iff.1 x.2 (g c) (Set.mem_range_self c))
  have hev (Q : K[X]) (x : Z) : eval₂ g x Q = 0 ↔ aeval x Q = 0 := by
    have h : (aeval x Q : A) = eval₂ g x Q := hom_eval₂ Q _ Z.subtype x
    rw [← h, ZeroMemClass.coe_eq_zero]
  exact (hev _ S').2 <| aeval_prod_eq_zero_of_mul_pow S' T' ((hev _ T').1 hT) ha
    fun k hk ↦ (hev _ (S' * T' ^ k)).1 (hST k hk)

end PositiveDegreeDescent

end New
