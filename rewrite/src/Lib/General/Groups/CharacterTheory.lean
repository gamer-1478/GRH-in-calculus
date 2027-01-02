import Lib.Adelic.Unitary.Defs
import Mathlib

/-!
# Characters as trace vectors of explicit matrix representations

Model. A character of `G` is a vector `g ↦ tr (ρ g)` in `ℂ^G`, where `ρ g` are matrices. Functions on
`G` carry the averaged hermitian product. The facts come from linear algebra: the average of the
matrices `ρ g` is idempotent; the average of `(ρ g)ᴴ (ρ g)` is an invariant inner product; the
eigenvalues of `ρ g` are roots of unity; the group algebra is a sum of matrix blocks.
-/

noncomputable section

namespace New

variable {G : Type*} [Group G] [Finite G] (f h : G → ℂ)

/-- The average over a finite set. -/
def finMean : ℂ := finsum f / Nat.card G

/-- The averaged hermitian product `⟨f, h⟩`. -/
def classInner : ℂ := finMean fun g ↦ starRingEnd ℂ (f g) * h g

/-- The element `∑ f g • g` of the group algebra. -/
@[simps]
def groupAlgElem : MonoidAlgebra ℂ G := ⟨Finsupp.equivFunOnFinite.symm f⟩

/-- `f` is the trace vector of a representation by matrices. -/
def IsChar {G : Type*} [Group G] (f : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ), ∀ g, f g = (ρ g).trace

/-- Class functions. -/
@[simp]
abbrev IsClassFunction : Prop := ∀ g x : G, f (x * g * x⁻¹) = f g

/-- An irreducible character: a character of norm one through whose representation every class
function acts by a scalar. -/
def IsIrreducibleChar : Prop :=
  IsChar f ∧ classInner f f = 1 ∧
  ∀ h : G → ℂ, IsClassFunction h → ∀ y : G,
    f 1 * finMean (fun t ↦ starRingEnd ℂ (f t) * h (t * y)) = classInner f h * f y

variable {f h}

section

omit [Finite G]

lemma IsIrreducibleChar.isChar (hf : IsIrreducibleChar f) : IsChar f := hf.left

lemma IsIrreducibleChar.classInner_self (hf : IsIrreducibleChar f) : classInner f f = 1 :=
  hf.right.left

lemma IsIrreducibleChar.mul_classInner_translate (hf : IsIrreducibleChar f) (hh : IsClassFunction h)
    (y : G) :
    f 1 * classInner f (fun t : G ↦ h (t * y)) = classInner f h * f y :=
  hf.right.right h hh y

end

/-! ## Averages -/

section Average

open ComplexConjugate Finset

variable {α β : Type*} {ι : Type*} [Finite α] [Finite β] {f : α → ℂ} {g : β → ℂ}

omit [Finite α] in
lemma finMean_eq [Fintype α] : finMean f = (∑ x : α, f x) / Fintype.card α := by
  rw [finMean, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]

@[simp]
lemma finMean_const_mul (c : ℂ) : finMean (fun x : α ↦ c * f x) = c * finMean f := by
  have := Fintype.ofFinite α
  rw [finMean_eq, finMean_eq, ← mul_sum, mul_div_assoc]

lemma finMean_sum (s : Finset ι) (f : ι → α → ℂ) :
    finMean (fun x : α ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, finMean (f i) := by
  have := Fintype.ofFinite α
  simp only [finMean_eq]
  rw [sum_comm, sum_div]

@[simp]
lemma finMean_const [Nonempty α] (c : ℂ) : finMean (fun _ : α ↦ c) = c := by
  have := Fintype.ofFinite α
  have h : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [finMean_eq, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ h]

lemma finMean_conj : finMean (fun x : α ↦ conj (f x)) = conj (finMean f) := by
  have := Fintype.ofFinite α
  rw [finMean_eq, finMean_eq, map_div₀, map_sum, map_natCast]

lemma finMean_equiv (e : β ≃ α) (hfg : ∀ x : β, f (e x) = g x) : finMean f = finMean g := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [finMean_eq, finMean_eq, Fintype.card_congr e, Fintype.sum_equiv e g f fun x ↦ (hfg x).symm]

/-- Fubini for averages. -/
lemma finMean_prod (f : α × β → ℂ) :
    finMean f = finMean fun x : α ↦ finMean fun y : β ↦ f (x, y) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [finMean_eq]
  rw [← sum_div, div_div, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card α : ℂ)]

/-- Averaging over a surjective image: all fibres have the same size. -/
lemma finMean_comp_surjective [AddGroup α] [AddGroup β] (p : α →+ β) (hp : Function.Surjective p)
    (f : β → ℂ) : finMean (fun x : α ↦ f (p x)) = finMean f := by
  have e : α ≃ β × p.ker :=
    (Equiv.sigmaFiberEquiv p).symm.trans (.sigmaEquivProdOfEquiv (p.fiberEquivKerOfSurjective hp))
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  -- each fibre of `p` is a translate of the kernel
  have fib (b : β) : (univ.filter fun a ↦ p a = b).card = Nat.card p.ker := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (p.fiberEquivKerOfSurjective hp b)
  have hsum : ∑ a, f (p a) = (Nat.card p.ker : ℂ) * ∑ b, f b := by
    rw [mul_sum, ← sum_fiberwise_of_maps_to (g := p) (t := univ) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sum_congr rfl fun a ha ↦ by rw [(mem_filter.1 ha).2], sum_const, fib, nsmul_eq_mul]
  have hcard : Fintype.card α = Fintype.card β * Nat.card p.ker := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod]
  have hk : (Nat.card p.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [finMean_eq, finMean_eq, hsum, hcard, Nat.cast_mul, mul_comm (Fintype.card β : ℂ),
    mul_div_mul_left _ _ hk]

/-- Fourier inversion on a finite abelian group. -/
lemma sum_finMean_mul_addChar {A : Type*} [AddCommGroup A] [Finite A] (φ : A → ℂ) (a : A) :
    ∑ l : AddChar A ℂ, finMean (fun x : A ↦ φ x * l (-x)) * l a = φ a := by
  classical
  have := Fintype.ofFinite A
  have h0 : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have orth (x : A) : ∑ l : AddChar A ℂ, l (-x) * l a =
      if x = a then (Fintype.card A : ℂ) else 0 := by
    simp_rw [← AddChar.map_add_eq_mul]
    rw [AddChar.sum_apply_eq_ite]
    simp [neg_add_eq_zero]
  calc _ = (∑ x, φ x * ∑ l : AddChar A ℂ, l (-x) * l a) / Fintype.card A := by
        simp only [finMean_eq, div_mul_eq_mul_div, sum_mul, mul_sum, mul_assoc]
        rw [← sum_div, sum_comm]
    _ = φ a := by
        simp [orth, mul_ite, h0]

end Average

/-! ## Characters from matrices -/

section Characters

open ComplexConjugate Matrix Finset
open scoped Kronecker

variable {S : Type*} [CommSemiring S] [Algebra S ℂ]
  {G : Type*} [Group G] {χ ψ f : G → ℂ}

/-- Any representation on a finite-dimensional space has a character, via a basis. -/
lemma isChar_of_representation {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ρ : Representation ℂ G V) : IsChar fun g ↦ LinearMap.trace ℂ V (ρ g) := by
  let b := Module.finBasis ℂ V
  refine ⟨_, ((LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom).comp ρ, fun g ↦ ?_⟩
  exact LinearMap.trace_eq_matrix_trace ℂ b (ρ g)

/-- Conversely every character is the trace of an `FDRep`. -/
lemma IsChar.exists_fdRep {G : Type*} [Group G] {χ : G → ℂ} (hχ : IsChar χ) :
    ∃ V : FDRep ℂ G, V.character = χ := by
  obtain ⟨n, ρ, h⟩ := hχ
  refine ⟨.of (Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp ρ), funext fun g ↦ ?_⟩
  rw [h]
  exact Matrix.trace_toLin'_eq (ρ g)

/-- A character with matrices indexed by any finite set. -/
lemma isChar_of_matrix {m : Type*} [Fintype m] [DecidableEq m] (ρ : G →* Matrix m m ℂ)
    (h : ∀ g, f g = (ρ g).trace) : IsChar f := by
  let e := Fintype.equivFin m
  refine ⟨_, (reindexAlgEquiv ℂ ℂ e).toAlgHom.toRingHom.toMonoidHom.comp ρ, fun g ↦ ?_⟩
  rw [h]
  exact (Equiv.sum_comp e.symm fun i ↦ ρ g i i).symm

/-- Product: the Kronecker product of the matrices. -/
lemma IsChar.mul (hχ : IsChar χ) (hψ : IsChar ψ) : IsChar (χ * ψ) := by
  obtain ⟨n, ρ, hρ⟩ := hχ
  obtain ⟨m, σ, hσ⟩ := hψ
  refine isChar_of_matrix
    { toFun := fun g ↦ ρ g ⊗ₖ σ g
      map_one' := by rw [map_one, map_one, one_kronecker_one]
      map_mul' := fun a b ↦ by rw [map_mul, map_mul, mul_kronecker_mul] }
    fun g ↦ ?_
  rw [Pi.mul_apply, hρ, hσ]
  exact (trace_kronecker _ _).symm

lemma isChar_monoidHom (l : G →* ℂ) : IsChar l :=
  ⟨1, (scalar (Fin 1)).toMonoidHom.comp l, fun g ↦ by simp [trace_fin_one]⟩

variable (S G) in
/-- The `S`-span of the characters, closed under pointwise product. -/
def virtualChars : Subalgebra S (G → ℂ) :=
  (Submodule.span S {f : G → ℂ | IsChar f}).toSubalgebra
    (Submodule.subset_span (isChar_monoidHom 1)) fun x y hx hy ↦ by
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem a b ha hb => exact Submodule.subset_span (ha.mul hb)
      | zero_left => simp
      | zero_right => simp
      | add_left a b c _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
      | add_right a b c _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
      | smul_left r a b _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
      | smul_right r a b _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

lemma isChar_zero : IsChar (0 : G → ℂ) := ⟨0, 1, fun g ↦ by simp [trace]⟩

/-- Sum: block diagonal matrices. -/
lemma IsChar.add (hχ : IsChar χ) (hψ : IsChar ψ) : IsChar (χ + ψ) := by
  obtain ⟨n, ρ, hρ⟩ := hχ
  obtain ⟨m, σ, hσ⟩ := hψ
  refine isChar_of_matrix (m := Fin n ⊕ Fin m)
    { toFun := fun g ↦ fromBlocks (ρ g) 0 0 (σ g)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [fromBlocks_multiply] }
    fun g ↦ ?_
  simp [hρ, hσ, trace, Fintype.sum_sum_type]

lemma isChar_of_mem_virtualChars (hf : f ∈ virtualChars ℕ G) : IsChar f := by
  change f ∈ Submodule.span ℕ {f : G → ℂ | IsChar f} at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isChar_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul n x _ hx =>
    induction n with
    | zero => rw [zero_smul]; exact isChar_zero
    | succ n ih => rw [succ_nsmul]; exact ih.add hx

lemma IsChar.comp (hχ : IsChar χ) {H : Type*} [Group H] (p : H →* G) : IsChar (χ ∘ p) := by
  obtain ⟨n, ρ, hρ⟩ := hχ
  exact ⟨n, ρ.comp p, fun g ↦ hρ (p g)⟩

lemma IsChar.mem_virtualChars (hχ : IsChar χ) : χ ∈ virtualChars S G := Submodule.subset_span hχ

lemma IsChar.isClassFunction (hχ : IsChar χ) : IsClassFunction χ := by
  obtain ⟨n, ρ, hρ⟩ := hχ
  intro g x
  rw [hρ, hρ, map_mul, trace_mul_comm, ← map_mul]
  congr 2
  group

variable [Finite G]

/-- The average of the matrices of a representation is idempotent, so its trace is its rank. -/
lemma IsChar.exists_finMean_eq_natCast (hχ : IsChar χ) : ∃ m : ℕ, finMean χ = m := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨n, ρ, hρ⟩ := hχ
  have h0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set P : Matrix (Fin n) (Fin n) ℂ := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g with hP
  have absorb (a : G) : ρ a * ∑ g, ρ g = ∑ g, ρ g := by
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g ↦ (map_mul ρ a g).symm
  have hsq : (∑ g, ρ g) * ∑ g, ρ g = (Fintype.card G : ℂ) • ∑ g, ρ g := by
    rw [sum_mul]
    simp only [absorb, sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  have idem : IsIdempotentElem (toLinAlgEquiv' P) := by
    refine IsIdempotentElem.map ?_ toLinAlgEquiv'
    change P * P = P
    rw [hP, smul_mul_assoc, mul_smul_comm, hsq, inv_smul_smul₀ h0]
  refine ⟨Module.finrank ℂ (LinearMap.range (toLinAlgEquiv' P)), ?_⟩
  rw [← (LinearMap.IsIdempotentElem.isProj_range _ idem).trace]
  change _ = LinearMap.trace ℂ (Fin n → ℂ) (toLin' P)
  rw [trace_toLin'_eq, hP, trace_smul, trace_sum, finMean_eq, div_eq_inv_mul, smul_eq_mul]
  simp only [hρ]

open scoped ComplexOrder in
/-- Averaging `(ρ g)ᴴ (ρ g)` gives an invariant inner product, so `χ (g⁻¹) = conj (χ g)`. -/
lemma IsChar.apply_inv (hχ : IsChar χ) (g : G) : χ g⁻¹ = conj (χ g) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨n, ρ, hρ⟩ := hχ
  set H : Matrix (Fin n) (Fin n) ℂ := ∑ a, (ρ a)ᴴ * ρ a with hH
  have hpos : H.PosDef := by
    rw [hH, ← add_sum_erase _ _ (mem_univ (1 : G)), map_one, conjTranspose_one, one_mul]
    exact PosDef.one.add_posSemidef (sum_induction _ PosSemidef (fun _ _ ↦ PosSemidef.add)
      PosSemidef.zero fun a _ ↦ posSemidef_conjTranspose_mul_self (ρ a))
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det H).1 hpos.isUnit
  have inv : (ρ g)ᴴ * H * ρ g = H := by
    rw [hH, mul_sum, sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun a ↦ ?_
    simp only [Equiv.coe_mulRight, map_mul, conjTranspose_mul, mul_assoc]
  have key : ρ g⁻¹ = H⁻¹ * (ρ g)ᴴ * H := by
    have h1 : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have h2 : (ρ g)ᴴ * H = H * ρ g⁻¹ := by
      have := congrArg (· * ρ g⁻¹) inv
      simpa only [mul_assoc, h1, mul_one] using this
    rw [mul_assoc, h2, nonsing_inv_mul_cancel_left _ _ hdet]
  rw [hρ, hρ, key, trace_mul_comm, mul_nonsing_inv_cancel_left _ _ hdet, trace_conjTranspose,
    starRingEnd_apply]

/-- Eigenvalues of a matrix of finite order are roots of unity. -/
lemma pow_eq_one_of_mem_roots_charpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {N : ℕ}
    (hA : A ^ N = 1) {z : ℂ} (hz : z ∈ A.charpoly.roots) : z ^ N = 1 := by
  have hdet : (scalar (Fin n) z - A).det = 0 := by
    rw [← eval_charpoly]
    exact (Polynomial.mem_roots'.1 hz).2
  obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 hdet
  have hAv : A *ᵥ v = z • v := by
    rw [sub_mulVec, sub_eq_zero] at h
    rw [← h]
    ext i
    simp [mulVec_diagonal]
  have hpow (k : ℕ) : (A ^ k) *ᵥ v = z ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, hAv, mulVec_smul, ih, smul_smul, ← pow_succ']
  have h1 := hpow N
  rw [hA, one_mulVec] at h1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have h2 := congrFun h1 i
  rw [Pi.smul_apply, smul_eq_mul] at h2
  exact mul_right_cancel₀ hi (by rw [one_mul, ← h2])

/-- The values of a character are algebraic integers: sums of roots of unity. -/
lemma IsChar.isIntegral (hχ : IsChar χ) (g : G) : IsIntegral ℤ (χ g) := by
  obtain ⟨n, ρ, hρ⟩ := hχ
  have hA : ρ g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rw [hρ, trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun z hz ↦ ?_
  exact IsIntegral.of_pow (orderOf_pos g)
    (by rw [pow_eq_one_of_mem_roots_charpoly hA hz]; exact isIntegral_one)

/-- `|χ g| ≤ χ 1`: there are `dim` eigenvalues, each of modulus one. -/
lemma IsChar.norm_apply_le (hχ : IsChar χ) (g : G) : ‖χ g‖ ≤ ‖χ 1‖ := by
  obtain ⟨n, ρ, hρ⟩ := hχ
  have hA : ρ g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  have h1 : ‖χ 1‖ = n := by rw [hρ, map_one, trace_one, Fintype.card_fin, Complex.norm_natCast]
  have hc : (ρ g).charpoly.roots.card ≤ n :=
    (Polynomial.card_roots' _).trans_eq (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin])
  have hz : ∀ z ∈ (ρ g).charpoly.roots, ‖z‖ = 1 := fun z hz ↦
    Complex.norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_roots_charpoly hA hz) (orderOf_pos g).ne'
  rw [h1, hρ, trace_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_congr rfl hz, Multiset.map_const', Multiset.sum_replicate, nsmul_one]
  exact_mod_cast hc

/-- The complex conjugate: the dual representation `(ρ g⁻¹)ᵀ`. -/
lemma IsChar.star (hχ : IsChar χ) : IsChar fun g : G ↦ conj (χ g) := by
  have hinv := hχ.apply_inv
  obtain ⟨n, ρ, hρ⟩ := hχ
  refine ⟨n,
    { toFun := fun g ↦ (ρ g⁻¹)ᵀ
      map_one' := by simp
      map_mul' := fun a b ↦ by rw [_root_.mul_inv_rev, map_mul, transpose_mul] }, fun g ↦ ?_⟩
  change conj (χ g) = ((ρ g⁻¹)ᵀ).trace
  rw [trace_transpose, ← hρ, hinv]

lemma IsChar.exists_classInner_eq (hχ : IsChar χ) (hf : f ∈ virtualChars S G) :
    ∃ m : S, classInner χ f = algebraMap S ℂ m := by
  change f ∈ Submodule.span S {f : G → ℂ | IsChar f} at hf
  have := Fintype.ofFinite G
  induction hf using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨m, hm⟩ := (hχ.star.mul hψ).exists_finMean_eq_natCast
    exact ⟨m, by rw [map_natCast]; exact hm⟩
  | zero => exact ⟨0, by simp [classInner, finMean]⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨m', hm'⟩ := hb
    refine ⟨m + m', ?_⟩
    rw [map_add, ← hm, ← hm']
    simp only [classInner, finMean_eq, Pi.add_apply, mul_add, sum_add_distrib, add_div]
  | smul r a _ ha =>
    obtain ⟨m, hm⟩ := ha
    refine ⟨r * m, ?_⟩
    rw [map_mul, ← hm, classInner, classInner, ← finMean_const_mul]
    congr 1
    funext g
    rw [Pi.smul_apply, Algebra.smul_def, mul_left_comm]

omit [Finite G] in
lemma comp_mem_virtualChars (hf : f ∈ virtualChars S G) {H : Type*} [Group H] [Finite H]
    (p : H →* G) : f ∘ p ∈ virtualChars S H := by
  change f ∈ Submodule.span S {f : G → ℂ | IsChar f} at hf
  change f ∘ p ∈ Submodule.span S {f : H → ℂ | IsChar f}
  induction hf using Submodule.span_induction with
  | mem χ hχ => exact Submodule.subset_span (hχ.comp p)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => exact Submodule.smul_mem _ r ha

omit [Finite G] in
lemma isClassFunction_of_mem_virtualChars (hf : f ∈ virtualChars S G) : IsClassFunction f := by
  change f ∈ Submodule.span S {f : G → ℂ | IsChar f} at hf
  intro g x
  induction hf using Submodule.span_induction with
  | mem χ hχ => exact IsChar.isClassFunction hχ g x
  | zero => rfl
  | add a b _ _ ha hb => rw [Pi.add_apply, Pi.add_apply, ha, hb]
  | smul r a _ ha => rw [Pi.smul_apply, Pi.smul_apply, ha]

end Characters

/-! ## Central idempotents of the group algebra -/

section CentralProjections

open MonoidAlgebra Finset Representation Function

variable {ι : Type _} [Fintype ι] [DecidableEq ι]
  {G : ι → Type _} [∀ i : ι, Group (G i)] [∀ i : ι, Finite (G i)] {H : Type*} [Group H]
  {x : ∀ i : ι, ℂ[G i]} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ H V) {e : ℂ[H]} {ρ : Representation ℂ (∀ i : ι, G i) V}

/-- An element of the group algebra is the sum of its coefficients times the basis. -/
lemma sum_single_coeff {H : Type*} [Fintype H] [Monoid H] (a : ℂ[H]) :
    ∑ s : H, single s (a.coeff s) = a := by
  classical
  ext g
  simp [Finsupp.single_apply]

/-- A class function commutes with every element of the group algebra. -/
lemma IsClassFunction.commute (he : IsClassFunction e.coeff) (x : ℂ[H]) : Commute x e := by
  have swap (t g : H) : e.coeff (g * t⁻¹) = e.coeff (t⁻¹ * g) := by
    have := he (t⁻¹ * g) t
    rwa [mul_inv_cancel_left] at this
  refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  rw [coeff_mul_apply_left x e, coeff_mul_apply_right e x]
  simp only [swap, mul_comm]

lemma asAlgebraHom_eq_sum [Fintype H] : σ.asAlgebraHom e = ∑ s : H, e.coeff s • σ s := by
  conv_lhs => rw [← sum_single_coeff e]
  simp only [map_sum, asAlgebraHom_single]

/-- A central idempotent: `e * e = e` with coefficients a class function. -/
def IsCentralProj (e : ℂ[H]) : Prop := IsIdempotentElem e ∧ IsClassFunction e.coeff

lemma IsCentralProj.isIdempotentElem (h : IsCentralProj e) : IsIdempotentElem e := h.left

lemma IsCentralProj.isClassFunction (h : IsCentralProj e) : IsClassFunction e.coeff := h.right

open scoped Classical in
/-- The tensor product: coefficients `∏ x_i (s_i)`. -/
@[simps!]
noncomputable def piTensorElem : (∀ i : ι, ℂ[G i]) →* ℂ[∀ i : ι, G i] where
  toFun x := groupAlgElem fun s : ∀ i : ι, G i ↦ ∏ i : ι, (x i).coeff (s i)
  map_one' := by
    refine MonoidAlgebra.ext (Finsupp.ext fun s ↦ ?_)
    simp [one_def, Finsupp.single_apply, prod_boole, funext_iff, eq_comm]
  map_mul' x y := by
    have := fun i ↦ Fintype.ofFinite (G i)
    refine MonoidAlgebra.ext (Finsupp.ext fun s ↦ ?_)
    -- convolution on a product group factors: a product of sums is a sum over tuples
    simp [coeff_mul_apply_left, Finsupp.sum_fintype, prod_univ_sum, Fintype.piFinset_univ,
      prod_mul_distrib]

lemma asAlgebraHom_piTensorElem_mulSingle (i : ι) (x : ℂ[G i]) :
    ρ.asAlgebraHom (piTensorElem (Pi.mulSingle i x)) =
      asAlgebraHom (ρ.comp (MonoidHom.mulSingle G i)) x := by
  classical
  have := fun j ↦ Fintype.ofFinite (G j)
  have key : piTensorElem (Pi.mulSingle i x) =
      ∑ g : G i, single (Pi.mulSingle i g) (x.coeff g) := by
    refine MonoidAlgebra.ext (Finsupp.ext fun s ↦ ?_)
    have lhs : (piTensorElem (Pi.mulSingle i x)).coeff s =
        x.coeff (s i) * ∏ j ∈ univ.erase i, (if s j = 1 then 1 else 0 : ℂ) := by
      change ∏ j, (Pi.mulSingle (M := fun j ↦ ℂ[G j]) i x j).coeff (s j) = _
      rw [← mul_prod_erase _ _ (mem_univ i), Pi.mulSingle_eq_same]
      congr 1
      refine prod_congr rfl fun j hj ↦ ?_
      simp [Pi.mulSingle_eq_of_ne (ne_of_mem_erase hj), one_def, Finsupp.single_apply, eq_comm]
    rw [lhs, prod_boole]
    have iff (g : G i) : Pi.mulSingle i g = s ↔ g = s i ∧ ∀ j ∈ univ.erase i, s j = 1 := by
      refine ⟨fun h ↦ ⟨by rw [← h, Pi.mulSingle_eq_same], fun j hj ↦ by
        rw [← h, Pi.mulSingle_eq_of_ne (ne_of_mem_erase hj)]⟩, fun ⟨h1, h2⟩ ↦ funext fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj
        rw [Pi.mulSingle_eq_same, h1]
      · rw [Pi.mulSingle_eq_of_ne hj, h2 j (mem_erase.2 ⟨hj, mem_univ j⟩)]
    simp [Finsupp.single_apply, iff, ite_and]
  rw [key, map_sum]
  conv_rhs => rw [← sum_single_coeff x, map_sum]
  simp [asAlgebraHom_single]

lemma piTensorElem_apply_eq_zero {v : V} (i : ι)
    (hv : asAlgebraHom (ρ.comp (MonoidHom.mulSingle G i)) (x i) v = 0) :
    ρ.asAlgebraHom (piTensorElem x) v = 0 := by
  have split : x = update x i 1 * Pi.mulSingle i (x i) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  rw [split, map_mul, map_mul, Module.End.mul_apply, asAlgebraHom_piTensorElem_mulSingle, hv,
    map_zero]

lemma piTensorElem_mul_eq_zero {y : (i : ι) → ℂ[G i]} (i : ι) (h_mul : x i * y i = 0) :
    piTensorElem x * piTensorElem y = 0 := by
  rw [← map_mul]
  refine MonoidAlgebra.ext (Finsupp.ext fun s ↦ ?_)
  change ∏ j, (x j * y j).coeff (s j) = 0
  exact prod_eq_zero (mem_univ i) (by rw [h_mul]; rfl)

namespace IsCentralProj

open scoped Classical in
lemma one_sub (h : IsCentralProj e) : IsCentralProj (1 - e) := by
  refine ⟨h.isIdempotentElem.one_sub, fun g x ↦ ?_⟩
  have h1 : (x * g * x⁻¹ = 1) ↔ g = 1 := conj_eq_one_iff
  simp [h.isClassFunction g x, one_def, Finsupp.single_apply, eq_comm (a := (1 : H)), h1]

lemma map (h : IsCentralProj e) (σ : ℂ →+* ℂ) : IsCentralProj (mapRingHom H σ e) :=
  ⟨h.isIdempotentElem.map (mapRingHom H σ), fun g x ↦ by simp [h.isClassFunction g x]⟩

lemma piTensorElem (h : ∀ i : ι, IsCentralProj (x i)) : IsCentralProj (New.piTensorElem x) := by
  refine ⟨IsIdempotentElem.map (show IsIdempotentElem x from
    funext fun i ↦ (h i).isIdempotentElem) New.piTensorElem, fun g s ↦ ?_⟩
  change ∏ i, (x i).coeff (s i * g i * (s i)⁻¹) = ∏ i, (x i).coeff (g i)
  exact prod_congr rfl fun i _ ↦ (h i).isClassFunction _ _

end IsCentralProj

end CentralProjections

/-! ## Matrix blocks, irreducibility and expansion of class functions -/

section IrreducibleCharacters

open MonoidAlgebra Finset ComplexConjugate Matrix Representation

variable {G H V : Type*} [Group G] [Finite G] [Group H] {χ f : G → ℂ}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {ρ : Representation ℂ G V}
  (Z : Type*) [CommSemiring Z] [Algebra Z ℂ]

section Blocks

variable {n : ℕ} {d : Fin n → ℕ} (e : ℂ[G] ≃ₐ[ℂ] ∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ)

/-- The `i`-th block of the group elements: a representation by matrices. -/
def blockRep (i : Fin n) : G →* Matrix (Fin (d i)) (Fin (d i)) ℂ :=
  (Pi.evalRingHom (fun j ↦ Matrix (Fin (d j)) (Fin (d j)) ℂ) i).toMonoidHom.comp
    ((e : ℂ[G] →+* _).toMonoidHom.comp (of ℂ G))

/-- The `i`-th block character. -/
def blockChar (i : Fin n) (g : G) : ℂ := (blockRep e i g).trace

omit [Finite G] in
lemma isChar_blockChar (i : Fin n) : IsChar (blockChar e i) := ⟨_, blockRep e i, fun _ ↦ rfl⟩

lemma block_eq_sum [Fintype G] (a : ℂ[G]) (i : Fin n) :
    e a i = ∑ g : G, a.coeff g • blockRep e i g := by
  have h (g : G) : single g (a.coeff g) = a.coeff g • of ℂ G g := by simp
  conv_lhs => rw [← sum_single_coeff a]
  simp only [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  rfl

/-- A class function summed against `ρ(z⁻¹)` commutes with the whole block, so it is scalar. -/
lemma exists_scalar_of_isClassFunction [Fintype G] {φ : G → ℂ} (hφ : IsClassFunction φ)
    (i : Fin n) : ∃ c : ℂ, ∑ z : G, φ z • blockRep e i z⁻¹ = scalar (Fin (d i)) c := by
  classical
  have h1 : e (groupAlgElem fun z ↦ φ z⁻¹) i = ∑ z : G, φ z • blockRep e i z⁻¹ := by
    rw [block_eq_sum]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun z ↦ by simp
  have hcl : IsClassFunction (groupAlgElem fun z ↦ φ z⁻¹).coeff := by
    intro g x
    change φ (x * g * x⁻¹)⁻¹ = φ g⁻¹
    rw [show (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ by group, hφ]
  have comm (A : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
      Commute A (e (groupAlgElem fun z ↦ φ z⁻¹) i) := by
    have := (hcl.commute (e.symm (Pi.single i A))).map e
    rw [e.apply_symm_apply] at this
    have := congrFun this.eq i
    simpa [Commute, SemiconjBy] using this
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single
    (M := e (groupAlgElem fun z ↦ φ z⁻¹) i) fun r s _ ↦ comm _
  exact ⟨c, h1 ▸ hc.symm⟩

/-- `∑ d_i tr (e a i) = |G| · a(1)`: the trace of left multiplication computed in two bases. -/
lemma sum_dim_mul_trace (a : ℂ[G]) :
    ∑ i : Fin n, (d i : ℂ) * (e a i).trace = Nat.card G * a.coeff 1 := by
  classical
  have := Fintype.ofFinite G
  let b : Module.Basis (Σ i : Fin n, Fin (d i) × Fin (d i)) ℂ ℂ[G] :=
    (Pi.basis fun i ↦ Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i))).map e.symm.toLinearEquiv
  have hblocks : LinearMap.trace ℂ ℂ[G] (LinearMap.mulLeft ℂ a) =
      ∑ i : Fin n, (d i : ℂ) * (e a i).trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fintype.sum_sigma]
    refine sum_congr rfl fun i _ ↦ ?_
    have entry (r s : Fin (d i)) :
        LinearMap.toMatrix b b (LinearMap.mulLeft ℂ a) ⟨i, (r, s)⟩ ⟨i, (r, s)⟩ = e a i r r := by
      have hrepr (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) :
          (Matrix.stdBasis ℂ (Fin (d i)) (Fin (d i))).repr M (r, s) = M r s := by
        simp [Matrix.stdBasis]
      simp [b, LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr, Matrix.stdBasis_eq_single,
        hrepr]
    simp only [diag_apply, Fintype.sum_prod_type, entry, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Matrix.trace, ← mul_sum]
  have hgroup : LinearMap.trace ℂ ℂ[G] (LinearMap.mulLeft ℂ a) = Nat.card G * a.coeff 1 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ), Matrix.trace]
    have entry (g : G) : LinearMap.toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
        (LinearMap.mulLeft ℂ a) g g = a.coeff 1 := by
      simp [LinearMap.toMatrix_apply, MonoidAlgebra.basis]
    simp only [diag_apply, entry, sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [← hblocks, hgroup]

end Blocks

/-! ### The averaged product is sesquilinear -/

lemma classInner_sum_smul_left {ι : Type*} [Fintype ι] (c : ι → ℂ) (χ : ι → G → ℂ)
    (f : G → ℂ) : classInner (∑ i, c i • χ i) f = ∑ i, conj (c i) * classInner (χ i) f := by
  simp only [classInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, sum_mul,
    mul_assoc, finMean_sum, finMean_const_mul]

omit [Group G] in
/-- Parseval's identity for an expansion. -/
lemma classInner_eq_sum_of_eq_sum {ι : Type*} [Fintype ι] {χ : ι → G → ℂ} {φ : G → ℂ}
    (hφ : φ = ∑ i : ι, classInner (χ i) φ • χ i) (f : G → ℂ) :
    classInner φ f = ∑ i : ι, conj (classInner (χ i) φ) * classInner (χ i) f := by
  conv_lhs => rw [hφ]
  simp only [classInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, sum_mul,
    mul_assoc, finMean_sum, finMean_const_mul]

/-- A unit vector with a nonzero integer coefficient on one axis is that axis vector. -/
lemma eq_of_eq_sum_of_classInner_eq_intCast {ι : Type*} [Fintype ι] {χ : ι → G → ℂ} {i : ι}
    {m : ℤ} (hf : f = ∑ j : ι, classInner (χ j) f • χ j) (h_norm : classInner f f = 1)
    (hf_one : 0 ≤ (f 1).re) (hχ_one : 0 < (χ i 1).re) (hm : classInner (χ i) f = m)
    (hm_ne : m ≠ 0) : f = χ i := by
  classical
  have pars : ∑ j : ι, Complex.normSq (classInner (χ j) f) = 1 := by
    have h := classInner_eq_sum_of_eq_sum hf f
    rw [h_norm] at h
    simp_rw [← Complex.normSq_eq_conj_mul_self] at h
    exact_mod_cast h.symm
  have hi : Complex.normSq (classInner (χ i) f) = (m : ℝ) ^ 2 := by
    rw [hm, Complex.normSq_intCast, sq]
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ m ^ 2 := by
      have := mul_self_pos.2 hm_ne
      nlinarith
    exact_mod_cast this
  have split := add_sum_erase univ (fun j ↦ Complex.normSq (classInner (χ j) f)) (mem_univ i)
  have rest_nonneg : 0 ≤ ∑ j ∈ univ.erase i, Complex.normSq (classInner (χ j) f) :=
    sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  have rest : ∑ j ∈ univ.erase i, Complex.normSq (classInner (χ j) f) = 0 := by linarith
  have others (j : ι) (hj : j ≠ i) : classInner (χ j) f = 0 :=
    Complex.normSq_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg _).1
      rest j (mem_erase.2 ⟨hj, mem_univ j⟩))
  have feq : f = (m : ℂ) • χ i := by
    conv_lhs => rw [hf]
    rw [sum_eq_single i (fun j _ hj ↦ by rw [others j hj, zero_smul]) (by simp), hm]
  have msq : (m : ℝ) ^ 2 = 1 := by linarith
  have hm1 : (m : ℝ) = 1 := by
    have hre : (f 1).re = (m : ℝ) * (χ i 1).re := by
      conv_lhs => rw [feq]
      simp
    have hmnn : 0 ≤ (m : ℝ) := nonneg_of_mul_nonneg_left (hre ▸ hf_one) hχ_one
    nlinarith
  have : (m : ℂ) = 1 := by exact_mod_cast hm1
  rw [feq, this, one_smul]

/-- A finite family of characters in which every class function expands. -/
structure IsExpansionFamily {ι : Type*} [Fintype ι] (χ : ι → G → ℂ) : Prop where
  isChar (i : ι) : IsChar (χ i)
  re_apply_one_pos (i : ι) : 0 < (χ i 1).re
  mul_classInner_translate {φ : G → ℂ} (hφ : IsClassFunction φ) (i : ι) (y : G) :
    χ i 1 * classInner (χ i) (fun x : G ↦ φ (x * y)) = classInner (χ i) φ * χ i y
  eq_sum {φ : G → ℂ} (hφ : IsClassFunction φ) : φ = ∑ i : ι, classInner (χ i) φ • χ i

variable (G) in
/-- The block characters of `ℂ[G] ≅ ∏ M_{d_i}(ℂ)` form such a family. -/
lemma exists_isExpansionFamily : ∃ (n : ℕ) (χ : Fin n → G → ℂ), IsExpansionFamily χ := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ ℂ[G]
  have h0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have one (i : Fin n) : blockChar e i 1 = d i := by
    rw [blockChar, map_one, trace_one, Fintype.card_fin]
  -- the Fourier coefficient of a translate
  have coeff (φ : G → ℂ) (i : Fin n) (c : ℂ)
      (hc : ∑ z : G, φ z • blockRep e i z⁻¹ = scalar (Fin (d i)) c) (y : G) :
      classInner (blockChar e i) (fun x ↦ φ (x * y)) = c * blockChar e i y / Fintype.card G := by
    have shift : ∑ x : G, φ (x * y) • blockRep e i x⁻¹ = blockRep e i y * scalar _ c := by
      rw [← hc, mul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight y) _ _ fun x ↦ ?_
      rw [Equiv.coe_mulRight, mul_smul_comm, ← map_mul]
      congr 2
      group
    have tr := congrArg trace shift
    rw [trace_sum, show scalar (Fin (d i)) c = c • 1 by rw [smul_one_eq_diagonal]; rfl,
      mul_smul_comm, mul_one, trace_smul, smul_eq_mul] at tr
    rw [classInner, finMean_eq]
    congr 1
    refine (sum_congr rfl fun x _ ↦ ?_).trans tr
    rw [trace_smul, smul_eq_mul, mul_comm]
    congr 1
    exact ((isChar_blockChar e i).apply_inv x).symm
  have inner (φ : G → ℂ) (i : Fin n) (c : ℂ)
      (hc : ∑ z : G, φ z • blockRep e i z⁻¹ = scalar (Fin (d i)) c) :
      classInner (blockChar e i) φ = c * d i / Fintype.card G := by
    simpa only [mul_one, one] using coeff φ i c hc 1
  refine ⟨n, blockChar e, isChar_blockChar e,
    fun i ↦ by rw [one, Complex.natCast_re]; exact_mod_cast (hd i).pos, ?_, ?_⟩
  · intro φ hφ i y
    obtain ⟨c, hc⟩ := exists_scalar_of_isClassFunction e hφ i
    rw [coeff φ i c hc, inner φ i c hc, one]
    ring
  · intro φ hφ
    funext g
    choose c hc using exists_scalar_of_isClassFunction e hφ
    have block (i : Fin n) :
        e (groupAlgElem (fun z ↦ φ z⁻¹) * single g 1) i = c i • blockRep e i g := by
      have h1 : e (groupAlgElem fun z ↦ φ z⁻¹) i = scalar (Fin (d i)) (c i) := by
        rw [block_eq_sum, ← hc i]
        exact Fintype.sum_equiv (Equiv.inv G) _ _ fun z ↦ by simp
      rw [map_mul, Pi.mul_apply, h1, show scalar (Fin (d i)) (c i) = c i • 1 by
        rw [smul_one_eq_diagonal]; rfl, smul_mul_assoc, one_mul]
      rfl
    have at_one : (groupAlgElem (fun z ↦ φ z⁻¹) * single g 1).coeff 1 = φ g := by
      rw [coeff_mul_single_apply]
      simp
    have tr := sum_dim_mul_trace e (groupAlgElem (fun z ↦ φ z⁻¹) * single g 1)
    rw [at_one] at tr
    simp only [block, trace_smul, smul_eq_mul, Nat.card_eq_fintype_card] at tr
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, fun i ↦ inner φ i (c i) (hc i), div_mul_eq_mul_div]
    rw [← sum_div, eq_div_iff h0, mul_comm, ← tr]
    exact sum_congr rfl fun i _ ↦ by rw [blockChar]; ring

/-- Criterion for irreducibility: norm one, and integer coefficient on a suitable block character. -/
lemma IsClassFunction.isIrreducibleChar_of_classInner_eq_intCast {I : G → ℂ}
    (hf : IsClassFunction f) (hI : IsClassFunction I) (h_inner_ne : classInner I f ≠ 0)
    (h_norm : classInner f f = 1) (h_re : 0 ≤ (f 1).re)
    (h_int : ∀ χ : G → ℂ, IsChar χ → classInner χ I ≠ 0 →
      (∀ y : G, χ 1 * classInner χ (fun x : G ↦ I (x * y)) = classInner χ I * χ y) →
      ∃ m : ℤ, classInner χ f = m) :
    IsIrreducibleChar f := by
  obtain ⟨n, χ, hχ⟩ := exists_isExpansionFamily G
  have : ∃ i, classInner (χ i) I ≠ 0 ∧ classInner (χ i) f ≠ 0 := by
    by_contra h
    refine h_inner_ne ?_
    rw [classInner_eq_sum_of_eq_sum (hχ.eq_sum hI)]
    refine sum_eq_zero fun i _ ↦ ?_
    by_cases hi : classInner (χ i) I = 0
    · rw [hi, map_zero, zero_mul]
    · rw [not_not.1 fun hf' ↦ h ⟨i, hi, hf'⟩, mul_zero]
  obtain ⟨i, hiI, hif⟩ := this
  obtain ⟨m, hm⟩ := h_int (χ i) (hχ.isChar i) hiI (hχ.mul_classInner_translate hI i)
  have hfi : f = χ i := eq_of_eq_sum_of_classInner_eq_intCast (hχ.eq_sum hf) h_norm h_re
    (hχ.re_apply_one_pos i) hm (by rintro rfl; exact hif (by rw [hm, Int.cast_zero]))
  refine ⟨hfi ▸ hχ.isChar i, h_norm, fun φ hφ y ↦ ?_⟩
  have := hχ.mul_classInner_translate hφ i y
  rw [← hfi] at this
  exact this

variable {Z} in
lemma IsClassFunction.mem_virtualChars (hf : IsClassFunction f)
    (h_coeff : ∀ χ : G → ℂ, IsChar χ → ∃ m : Z, classInner χ f = algebraMap Z ℂ m) :
    f ∈ virtualChars Z G := by
  obtain ⟨n, χ, hχ⟩ := exists_isExpansionFamily G
  rw [hχ.eq_sum hf]
  refine sum_mem fun i _ ↦ ?_
  obtain ⟨m, hm⟩ := h_coeff (χ i) (hχ.isChar i)
  rw [hm, algebraMap_smul]
  exact Subalgebra.smul_mem _ (hχ.isChar i).mem_virtualChars m

/-- If `a` vanishes wherever `∑ f g • g` does, then `a` is recovered from its product with it. -/
lemma IsClassFunction.exists_eq_mul_groupAlgElem_mul {G : Type*} [Group G] [Finite G]
    {f : G → ℂ} (hf : IsClassFunction f) (a : ℂ[G])
    (ha : ∀ V : FDRep ℂ G, asAlgebraHom V.ρ (groupAlgElem f) = 0 → asAlgebraHom V.ρ a = 0) :
    ∃ u : ℂ[G], a = u * groupAlgElem f * a := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨n, d, -, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ ℂ[G]
  have hf' : IsClassFunction fun z ↦ f z⁻¹ := fun g x ↦ by
    change f (x * g * x⁻¹)⁻¹ = f g⁻¹
    rw [show (x * g * x⁻¹)⁻¹ = x * g⁻¹ * x⁻¹ by group, hf]
  choose c hc using exists_scalar_of_isClassFunction e hf'
  have block (i : Fin n) : e (groupAlgElem f) i = c i • 1 := by
    rw [block_eq_sum, show c i • (1 : Matrix (Fin (d i)) (Fin (d i)) ℂ) = scalar _ (c i) by
      rw [smul_one_eq_diagonal]; rfl, ← hc i]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun z ↦ by simp
  refine ⟨e.symm fun i ↦ (c i)⁻¹ • 1, e.injective (funext fun i ↦ ?_)⟩
  rw [map_mul, map_mul, e.apply_symm_apply, Pi.mul_apply, Pi.mul_apply, block]
  by_cases hi : c i = 0
  · -- the block representation kills `∑ f g • g`, hence `a`
    let r : Representation ℂ G (Fin (d i) → ℂ) :=
      Matrix.toLinAlgEquiv'.toAlgHom.toRingHom.toMonoidHom.comp (blockRep e i)
    have act (b : ℂ[G]) : r.asAlgebraHom b = Matrix.toLinAlgEquiv' (e b i) := by
      rw [asAlgebraHom_eq_sum, block_eq_sum, map_sum]
      simp only [map_smul]
      rfl
    have h := ha (.of r) (by
      change r.asAlgebraHom (groupAlgElem f) = 0
      rw [act, block, hi, zero_smul, map_zero])
    change r.asAlgebraHom a = 0 at h
    rw [act] at h
    have h' : e a i = 0 := Matrix.toLinAlgEquiv'.injective (by rw [h, map_zero])
    rw [h', mul_zero]
  · rw [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hi, one_smul, one_mul]

/-- The three criteria in one statement. -/
lemma isIrreducibleChar_and_mem_virtualChars_and_exists_mul {G : Type*} [Group G] [Finite G]
    {f : G → ℂ} (hf_class : IsClassFunction f) :
    (∀ I : G → ℂ, IsClassFunction I → classInner I f ≠ 0 → classInner f f = 1 → 0 ≤ (f 1).re →
      (∀ χ : G → ℂ, IsChar χ → classInner χ I ≠ 0 →
        (∀ y : G, χ 1 * classInner χ (fun x : G ↦ I (x * y)) = classInner χ I * χ y) →
        ∃ m : ℤ, classInner χ f = m) →
      IsIrreducibleChar f) ∧
    ((∀ χ : G → ℂ, IsChar χ → ∃ m : Z, classInner χ f = algebraMap Z ℂ m) → f ∈ virtualChars Z G) ∧
    ∀ a : ℂ[G],
      (∀ V : FDRep ℂ G, asAlgebraHom V.ρ (groupAlgElem f) = 0 → asAlgebraHom V.ρ a = 0) →
      ∃ u : ℂ[G], a = u * groupAlgElem f * a :=
  ⟨fun _ ↦ hf_class.isIrreducibleChar_of_classInner_eq_intCast, hf_class.mem_virtualChars,
    hf_class.exists_eq_mul_groupAlgElem_mul⟩

/-- If `⟨χ̄∘i, χ_ρ⟩`-type average vanishes, then `∑ χ (i g * s) • g` kills `ρ`. -/
lemma IsChar.asAlgebraHom_groupAlgElem_eq_zero {χ : H → ℂ} (hχ : IsChar χ) (i : G →* H) (s : H)
    (h_mean : finMean (χ ∘ i * ρ.character) = 0) :
    ρ.asAlgebraHom (groupAlgElem fun x : G ↦ χ (i x * s)) = 0 := by
  classical
  have := Fintype.ofFinite G
  have h0 : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨m, τ, hτ⟩ := hχ
  let b := Module.finBasis ℂ V
  let M : G →* Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.toRingHom.toMonoidHom.comp ρ
  -- the Kronecker representation `τ∘i ⊗ ρ`
  let K : G →* Matrix (Fin m × Fin (Module.finrank ℂ V)) (Fin m × Fin (Module.finrank ℂ V)) ℂ :=
    { toFun := fun g ↦ Matrix.kroneckerMap (· * ·) (τ (i g)) (M g)
      map_one' := by simp only [map_one, one_kronecker_one]
      map_mul' := fun x y ↦ by simp only [map_mul, mul_kronecker_mul] }
  have trK (g : G) : (K g).trace = χ (i g) * ρ.character g := by
    change (Matrix.kroneckerMap (· * ·) (τ (i g)) (M g)).trace = _
    rw [trace_kronecker, hτ, Representation.character, LinearMap.trace_eq_matrix_trace ℂ b]
    rfl
  set S := ∑ g, K g with hS
  have absorb (a : G) : K a * S = S := by
    rw [hS, mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g ↦ (map_mul K a g).symm
  -- its average is idempotent with trace zero, hence zero
  have hSsq : S * S = (Fintype.card G : ℂ) • S := by
    have h1 : S * S = ∑ a, K a * S := by rw [← sum_mul, ← hS]
    rw [h1]
    simp only [absorb, sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  have htr : S.trace = 0 := by
    rw [finMean_eq, div_eq_zero_iff] at h_mean
    rw [hS, trace_sum]
    simp only [trK]
    exact h_mean.resolve_right h0
  have hS0 : S = 0 := by
    set P := (Fintype.card G : ℂ)⁻¹ • S with hP
    have idem : IsIdempotentElem (toLinAlgEquiv' P) := by
      refine IsIdempotentElem.map ?_ toLinAlgEquiv'
      change P * P = P
      rw [hP, smul_mul_assoc, mul_smul_comm, hSsq, inv_smul_smul₀ h0]
    have hP0 : toLinAlgEquiv' P = 0 := by
      refine LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero idem ?_
      change LinearMap.trace ℂ _ (toLin' P) = 0
      rw [trace_toLin'_eq, hP, trace_smul, htr, smul_zero]
    have : P = 0 := toLinAlgEquiv'.injective (by rw [hP0, map_zero])
    rw [hP] at this
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero h0)
  -- contract the first tensor factor against `τ s`
  have contract : ∑ g, χ (i g * s) • M g = 0 := by
    ext p q
    have entry (a c : Fin m) : ∑ g, τ (i g) a c * M g p q = 0 := by
      have := congrFun (congrFun hS0 (a, p)) (c, q)
      rw [hS, Matrix.sum_apply] at this
      exact this
    have expand (g : G) : χ (i g * s) = ∑ a, ∑ c, τ (i g) a c * τ s c a := by
      rw [hτ, map_mul]
      rfl
    rw [Matrix.sum_apply, Matrix.zero_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, expand, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun a _ ↦ ?_
    rw [sum_comm]
    refine sum_eq_zero fun c _ ↦ ?_
    simp_rw [mul_right_comm]
    rw [← sum_mul, entry, zero_mul]
  apply (LinearMap.toMatrixAlgEquiv b).injective
  rw [map_zero, asAlgebraHom_eq_sum, map_sum, ← contract]
  exact sum_congr rfl fun g _ ↦ map_smul _ _ _

/-- `∑ conj (χ g) • g` kills `ρ` iff `χ` is orthogonal to the character of `ρ`. -/
lemma IsChar.asAlgebraHom_groupAlgElem_eq_zero_iff (h : IsChar χ) :
    ρ.asAlgebraHom (groupAlgElem (conj ∘ χ)) = 0 ↔ classInner χ ρ.character = 0 := by
  have := Fintype.ofFinite G
  refine ⟨fun h_zero ↦ ?_, fun h_zero ↦ ?_⟩
  · have := congrArg (LinearMap.trace ℂ V) h_zero
    rw [asAlgebraHom_eq_sum, map_sum, map_zero] at this
    simp only [map_smul, smul_eq_mul] at this
    rw [classInner, finMean_eq, div_eq_zero_iff]
    exact Or.inl this
  · have := h.star.asAlgebraHom_groupAlgElem_eq_zero (ρ := ρ) (.id G) 1 h_zero
    simpa only [MonoidHom.id_apply, mul_one, Function.comp_def] using this

end IrreducibleCharacters

end New

/-! ## Integrality of central projections -/

section ProjectionCharacter

open MonoidAlgebra LinearMap Representation

variable {G : Type*} [Group G] [Finite G] {e : ℂ[G]}

/-- `g ↦ |G| e(g)` is the character of `G` on the image of the idempotent (dualised), of dimension at
most `|G|`. -/
lemma New.IsCentralProj.exists_character_eq_and_finrank_le_card (h : IsCentralProj e) :
    ∃ V : FDRep ℂ G,
      V.character = (fun g : G ↦ Nat.card G * e.coeff g) ∧
      Module.finrank ℂ V ≤ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have : Module.Finite ℂ ℂ[G] := Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  let P : ℂ[G] →ₗ[ℂ] ℂ[G] := mulLeft ℂ e
  let W := range P
  have comm (g : G) : single g (1 : ℂ) * e = e * single g 1 :=
    (IsClassFunction.commute h.isClassFunction (single g 1)).eq
  have maps (g : G) : ∀ x, mulLeft ℂ (single g (1 : ℂ)) (P x) ∈ W := fun x ↦
    ⟨single g 1 * x, by simp [P, ← mul_assoc, comm]⟩
  have fix : ∀ x ∈ W, P x = x := by
    rintro _ ⟨y, rfl⟩
    simp [P, ← mul_assoc, h.isIdempotentElem.eq]
  have pres (g : G) : ∀ x ∈ W, mulLeft ℂ (single g (1 : ℂ)) x ∈ W := fun x hx ↦
    fix x hx ▸ maps g x
  let r : Representation ℂ G W :=
    { toFun := fun g ↦ (mulLeft ℂ (single g (1 : ℂ))).restrict (pres g)
      map_one' := by
        refine LinearMap.ext fun x ↦ Subtype.ext ?_
        simp [← one_def]
      map_mul' := fun a b ↦ by
        refine LinearMap.ext fun x ↦ Subtype.ext ?_
        simp [← mul_assoc, single_mul_single] }
  -- the trace on `W` is the trace of translation after projection on the whole algebra
  have tr (g : G) : trace ℂ W (r g) = Nat.card G * e.coeff g⁻¹ := by
    have hres : r g = (mulLeft ℂ (single g (1 : ℂ)) ∘ₗ P).restrict (fun x _ ↦ maps g x) := by
      refine LinearMap.ext fun x ↦ Subtype.ext ?_
      change single g 1 * (x : ℂ[G]) = single g 1 * P x
      rw [fix x x.2]
    rw [hres, trace_restrict_eq_of_forall_mem W _ (maps g),
      trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ), Matrix.trace]
    have entry (s : G) : toMatrix (MonoidAlgebra.basis G ℂ) (MonoidAlgebra.basis G ℂ)
        (mulLeft ℂ (single g (1 : ℂ)) ∘ₗ P) s s = e.coeff g⁻¹ := by
      have : (single g (1 : ℂ) * (e * single s 1)).coeff s = e.coeff g⁻¹ := by
        rw [coeff_single_mul_apply, one_mul, coeff_mul_single_apply, mul_one,
          mul_inv_cancel_right]
      simpa [toMatrix_apply, MonoidAlgebra.basis, P] using this
    simp only [Matrix.diag_apply, entry, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  have hdual : IsChar fun g : G ↦ (Nat.card G : ℂ) * e.coeff g := by
    have h1 : IsChar fun g : G ↦ (Nat.card G : ℂ) * e.coeff g⁻¹ := by
      have := isChar_of_representation r
      simpa only [tr] using this
    have h2 := h1.star
    have h3 : (fun g : G ↦ (Nat.card G : ℂ) * e.coeff g) =
        fun g ↦ starRingEnd ℂ ((Nat.card G : ℂ) * e.coeff g⁻¹) := by
      funext g
      rw [← h1.apply_inv g, inv_inv]
    rw [h3]
    exact h2
  -- realise it on a space whose dimension is that of `W`
  have dim_one : (Module.finrank ℂ W : ℂ) = Nat.card G * e.coeff 1 := by
    rw [← trace_one ℂ W, ← map_one r, tr, inv_one]
  obtain ⟨V, hV⟩ := hdual.exists_fdRep
  refine ⟨V, hV, ?_⟩
  have h1 : (Module.finrank ℂ V : ℂ) = Module.finrank ℂ W := by
    rw [← V.char_one, hV, dim_one]
  have h2 : Module.finrank ℂ V = Module.finrank ℂ W := by exact_mod_cast h1
  rw [h2]
  refine (Submodule.finrank_le W).trans_eq ?_
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ), Nat.card_eq_fintype_card]

lemma New.IsCentralProj.isChar_card_mul_coeff (h : IsCentralProj e) :
    IsChar fun g : G ↦ Nat.card G * e.coeff g := by
  obtain ⟨V, hV, -⟩ := h.exists_character_eq_and_finrank_le_card
  rw [← hV]
  exact isChar_of_representation V.ρ

/-- The coefficients of a central idempotent have modulus at most `1`. -/
lemma New.IsCentralProj.norm_coeff_le_one (h : IsCentralProj e) (g : G) : ‖e.coeff g‖ ≤ 1 := by
  obtain ⟨V, hV, h_dim⟩ := h.exists_character_eq_and_finrank_le_card
  have hchar : IsChar V.character := isChar_of_representation V.ρ
  have key : (Nat.card G : ℝ) * ‖e.coeff g‖ ≤ Nat.card G := by
    calc (Nat.card G : ℝ) * ‖e.coeff g‖ = ‖V.character g‖ := by
          rw [hV, norm_mul, Complex.norm_natCast]
      _ ≤ ‖V.character 1‖ := hchar.norm_apply_le g
      _ ≤ Nat.card G := by
          rw [V.char_one, Complex.norm_natCast]
          exact_mod_cast h_dim
  have pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  exact le_of_mul_le_mul_left (by rwa [mul_one]) pos

end ProjectionCharacter

/-! ## Central projections as orthogonal projections -/

section CentralConvolution

open scoped ComplexConjugate

namespace New.IsCentralProj

variable {G : Type*} [Group G] [Fintype G] {e : MonoidAlgebra ℂ G}

lemma self_adjoint {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (he : IsCentralProj e) (σ : ℂ ≃+* ℂ)
    (B : V →ₛₗ[(↑σ⁻¹ : ℂ →+* ℂ).comp ((starRingEnd ℂ).comp (σ : ℂ →+* ℂ))] V →ₗ[ℂ] ℂ)
    (hB : ∀ (s : G) (x y : V), B (ρ s x) (ρ s y) = B x y) (x y : V) :
    B (ρ.asAlgebraHom e x) y = B x (ρ.asAlgebraHom e y) := by
  -- the coefficients of `σ e` satisfy `c(s⁻¹) = conj c(s)`
  have sym (s : G) : σ⁻¹ (conj (σ (e.coeff s))) = e.coeff s⁻¹ := by
    have h := (he.map (σ : ℂ →+* ℂ)).isChar_card_mul_coeff.apply_inv s
    have h0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have h' : σ (e.coeff s⁻¹) = conj (σ (e.coeff s)) := by
      apply mul_left_cancel₀ h0
      simpa using h
    rw [← h']
    exact σ.symm_apply_apply _
  have adj (s : G) : B (ρ s x) y = B x (ρ s⁻¹ y) := by
    have h := hB s x (ρ s⁻¹ y)
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
  simp only [asAlgebraHom_eq_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
    LinearMap.map_smulₛₗ, map_smul, RingHom.id_apply]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun s ↦ ?_
  rw [adj, Equiv.inv_apply, ← sym s]
  rfl

/-- Convolution with a central idempotent does not increase `ℓ²` norms: `‖Pf‖² = ⟨f, Pf⟩` and
Cauchy–Schwarz. -/
lemma sum_norm_sq_conv_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (he : IsCentralProj e) {H : Type*} [Group H] [Fintype H] (φ : G →* H) (f : H → V) :
    ∑ s : H, ‖∑ t : G, e.coeff t • f ((φ t)⁻¹ * s)‖ ^ 2 ≤ ∑ s : H, ‖f s‖ ^ 2 := by
  classical
  let P (a : H → V) (s : H) : V := ∑ t : G, e.coeff t • a ((φ t)⁻¹ * s)
  have sym (t : G) : conj (e.coeff t) = e.coeff t⁻¹ := by
    have h := he.isChar_card_mul_coeff.apply_inv t
    have h0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [map_mul, map_natCast] at h
    exact (mul_left_cancel₀ h0 h).symm
  have idem (u : G) : ∑ t : G, e.coeff t * e.coeff (t⁻¹ * u) = e.coeff u := by
    have h := congrArg (fun a : MonoidAlgebra ℂ G ↦ a.coeff u) he.isIdempotentElem.eq
    simpa [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype] using h
  have adj (a b : H → V) :
      ∑ s, inner ℂ (P a s) (b s) = ∑ s, inner ℂ (a s) (P b s) := by
    simp only [P, sum_inner, inner_sum, inner_smul_left, inner_smul_right, sym]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun t ↦ ?_
    refine Fintype.sum_equiv (Equiv.mulLeft (φ t)⁻¹) _ _ fun s ↦ ?_
    simp [mul_assoc]
  have PP (a : H → V) : P (P a) = P a := by
    funext s
    simp only [P, Finset.smul_sum, smul_smul]
    have reindex (t : G) : ∑ w, (e.coeff t * e.coeff w) • a ((φ w)⁻¹ * ((φ t)⁻¹ * s)) =
        ∑ u, (e.coeff t * e.coeff (t⁻¹ * u)) • a ((φ u)⁻¹ * s) :=
      (Fintype.sum_equiv (Equiv.mulLeft t⁻¹) _ _ fun u ↦ by simp [mul_assoc]).symm
    simp only [reindex]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, idem]
  have key : ∑ s, ‖P f s‖ ^ 2 ≤ ∑ s, ‖f s‖ * ‖P f s‖ := by
    have h : ∑ s, inner ℂ (P f s) (P f s) = ∑ s, inner ℂ (f s) (P f s) := by
      rw [adj, PP]
    have h' := congrArg Complex.re h
    simp only [Complex.re_sum] at h'
    calc ∑ s, ‖P f s‖ ^ 2 = ∑ s, (inner ℂ (P f s) (P f s)).re :=
          Finset.sum_congr rfl fun s _ ↦ (inner_self_eq_norm_sq (𝕜 := ℂ) (P f s)).symm
      _ = ∑ s, (inner ℂ (f s) (P f s)).re := h'
      _ ≤ _ := Finset.sum_le_sum fun s _ ↦
          (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun s ↦ ‖f s‖) (fun s ↦ ‖P f s‖)
  have nn : 0 ≤ ∑ s, ‖P f s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have nf : 0 ≤ ∑ s, ‖f s‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change ∑ s, ‖P f s‖ ^ 2 ≤ _
  rcases eq_or_lt_of_le nn with h0 | hpos
  · rw [← h0]; exact nf
  · have := (pow_le_pow_left₀ nn key 2).trans cs
    rw [sq] at this
    exact le_of_mul_le_mul_right this hpos

end New.IsCentralProj

end CentralConvolution

end
