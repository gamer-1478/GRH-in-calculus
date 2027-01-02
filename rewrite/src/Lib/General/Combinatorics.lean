import Lib.Base

/-!
# The q-binomial theorem, fibre sums, and Schur polynomials

* Subspaces are counted by counting independent tuples of vectors; the q-binomial theorem is then an
  identity between explicit polynomials, proved from a Pascal recursion.
* Sums over an image are regrouped by the fibres of the map.
* The Schur polynomial `s_l` is the determinant of first columns of powers of the companion matrix.
  The row vectors `(1, r, …, r^(a-1))` are left eigenvectors of that matrix.
* Vanishing linear forms are read coefficient by coefficient from a polynomial identity.
-/

open Finset Matrix

/-! ## Counting subspaces -/

/-- `∏ l < m, (1 - q ^ l * X)`. -/
@[simp]
noncomputable abbrev New.SiegelWeil.qPochhammer (q m : ℕ) (X : ℂ) : ℂ :=
  ∏ l ∈ range m, (1 - (q : ℂ) ^ l * X)

/-- `(-X) ^ d * q ^ (d choose 2)` for a subspace `U` of `k^n` of dimension `d`, `q = #k`. -/
noncomputable abbrev New.heckePolyCoeff {n k : Type*} [Field k] (X : ℂ) (U : Submodule k (n → k)) :
    ℂ :=
  (-X) ^ Module.finrank k U * (Nat.card k : ℂ) ^ (Module.finrank k U).choose 2

/-- Gaussian binomial coefficient, by the Pascal recursion
`[d+1, j+1] = q^(j+1) [d, j+1] + [d, j]`. -/
def New.gaussCount (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, j + 1 => q ^ (j + 1) * New.gaussCount q d (j + 1) + New.gaussCount q d j

/-- `∏ i < j, (q^d - q^i)`: the number of independent `j`-tuples of vectors in `F_q^d`. -/
def New.qFalling (q d j : ℕ) : ℤ := ∏ i ∈ range j, ((q : ℤ) ^ d - (q : ℤ) ^ i)

lemma New.qFalling_succ (q d j : ℕ) :
    qFalling q d (j + 1) = qFalling q d j * ((q : ℤ) ^ d - (q : ℤ) ^ j) :=
  prod_range_succ _ _

lemma New.qFalling_succ_succ (q d j : ℕ) :
    qFalling q (d + 1) (j + 1) = ((q : ℤ) ^ (d + 1) - 1) * (q : ℤ) ^ j * qFalling q d j := by
  have h : ∀ i, (q : ℤ) ^ (d + 1) - (q : ℤ) ^ (i + 1) = (q : ℤ) * ((q : ℤ) ^ d - (q : ℤ) ^ i) :=
    fun i ↦ by ring
  rw [qFalling, prod_range_succ']
  simp only [h, prod_mul_distrib, prod_const, card_range, pow_zero, qFalling]
  ring

lemma New.gaussCount_eq_zero_of_lt (q : ℕ) : ∀ {d j : ℕ}, d < j → gaussCount q d j = 0 := by
  intro d
  induction d with
  | zero =>
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp [gaussCount]
  | succ d ih =>
    intro j hj
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    simp [gaussCount, ih (show d < j + 1 by omega), ih (show d < j by omega)]

/-- Product formula: `[d, j] · #(bases of F_q^j) = #(independent j-tuples in F_q^d)`. -/
lemma New.gaussCount_mul_qFalling (q d j : ℕ) :
    (gaussCount q d j : ℤ) * qFalling q j j = qFalling q d j := by
  induction d generalizing j with
  | zero =>
    cases j with
    | zero => simp [gaussCount, qFalling]
    | succ j =>
      have : qFalling q 0 (j + 1) = 0 :=
        prod_eq_zero (mem_range.2 j.succ_pos) (by simp)
      simp [gaussCount, this]
  | succ d ih =>
    cases j with
    | zero => simp [gaussCount, qFalling]
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      rw [qFalling_succ_succ q j j, qFalling_succ q d j] at h1
      simp only [qFalling_succ_succ, gaussCount]
      push_cast
      linear_combination (q : ℤ) ^ (j + 1) * h1 + ((q : ℤ) ^ (j + 1) - 1) * (q : ℤ) ^ j * h2

/-- The q-binomial theorem as a polynomial identity:
`∑ j ≤ d, [d, j] (-X)^j q^(j choose 2) = ∏ i < d, (1 - q^i X)`. -/
lemma New.sum_gaussCount (q d : ℕ) (X : ℂ) :
    ∑ j ∈ range (d + 1), (gaussCount q d j : ℂ) * (-X) ^ j * (q : ℂ) ^ j.choose 2 =
      SiegelWeil.qPochhammer q d X := by
  induction d generalizing X with
  | zero => simp [gaussCount]
  | succ d ih =>
    set a : ℕ → ℂ := fun j ↦
      (gaussCount q d j : ℂ) * (-((q : ℂ) * X)) ^ j * (q : ℂ) ^ j.choose 2 with ha
    have hsplit : ∀ j, (gaussCount q (d + 1) (j + 1) : ℂ) * (-X) ^ (j + 1) *
        (q : ℂ) ^ (j + 1).choose 2 = a (j + 1) + (-X) * a j := by
      intro j
      simp only [ha, gaussCount, Nat.choose_succ_succ', Nat.choose_one_right]
      push_cast
      rw [show -((q : ℂ) * X) = (q : ℂ) * -X by ring]
      simp only [mul_pow, pow_add, pow_succ]
      ring
    have h0 : a 0 = 1 := by simp [ha, gaussCount]
    have htop : a (d + 1) = 0 := by simp [ha, gaussCount_eq_zero_of_lt q d.lt_succ_self]
    have hshift : ∑ j ∈ range (d + 1), a (j + 1) + 1 = ∑ j ∈ range (d + 1), a j := by
      rw [← h0, ← sum_range_succ' a, sum_range_succ, htop, add_zero]
    have hprod : SiegelWeil.qPochhammer q (d + 1) X =
        SiegelWeil.qPochhammer q d ((q : ℂ) * X) * (1 - X) := by
      simp only [SiegelWeil.qPochhammer]
      rw [prod_range_succ', pow_zero, one_mul]
      congr 1
      exact prod_congr rfl fun i _ ↦ by ring
    have hsum : ∑ j ∈ range (d + 1), a j = SiegelWeil.qPochhammer q d ((q : ℂ) * X) := ih _
    rw [sum_range_succ', hprod, ← hsum]
    simp only [hsplit, sum_add_distrib, ← mul_sum]
    simp only [gaussCount, Nat.cast_one, pow_zero, Nat.choose_zero_succ, mul_one]
    linear_combination hshift

/-- A `d`-dimensional space over a field with `q` elements has `[d, j]` subspaces of dimension `j`:
each subspace is counted once for each of its bases. -/
lemma New.card_submodule_finrank (k V : Type*) [Field k] [Finite k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (j : ℕ) (hj : j ≤ Module.finrank k V) :
    Nat.card {U : Submodule k V // Module.finrank k U = j} =
      gaussCount (Nat.card k) (Module.finrank k V) j := by
  classical
  have := Fintype.ofFinite k
  have : Finite V := Module.finite_of_finite k
  have : Finite (Submodule k V) := Finite.of_injective _ SetLike.coe_injective
  have := Fintype.ofFinite {U : Submodule k V // Module.finrank k U = j}
  -- number of independent tuples
  have tuples : ∀ (W : Type _) [AddCommGroup W] [Module k W] [FiniteDimensional k W],
      j ≤ Module.finrank k W →
      (Nat.card {s : Fin j → W // LinearIndependent k s} : ℤ) =
        qFalling (Nat.card k) (Module.finrank k W) j := by
    intro W _ _ _ hW
    have : Finite W := Module.finite_of_finite k
    rw [card_linearIndependent hW, qFalling, ← Fin.prod_univ_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos (by omega)),
      Nat.card_eq_fintype_card]
    push_cast
    rfl
  -- a tuple of vectors of V is a subspace together with a basis of it
  let f : (Σ U : {U : Submodule k V // Module.finrank k U = j},
        {t : Fin j → U.1 // LinearIndependent k t}) → {s : Fin j → V // LinearIndependent k s} :=
    fun p ↦ ⟨p.1.1.subtype ∘ p.2.1, p.2.2.map' _ (Submodule.ker_subtype _)⟩
  have span_f : ∀ p, Submodule.span k (Set.range (f p).1) = p.1.1 := by
    intro p
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact (p.2.1 i).2
    · rw [finrank_span_eq_card (f p).2, Fintype.card_fin, p.1.2]
  have f_bij : Function.Bijective f := by
    constructor
    · intro p p' h
      have hU : p.1 = p'.1 := Subtype.ext (by rw [← span_f p, ← span_f p', h])
      obtain ⟨U, t⟩ := p
      obtain ⟨U', t'⟩ := p'
      obtain rfl : U = U' := hU
      have : t = t' := Subtype.ext (funext fun i ↦
        Subtype.ext (congrFun (congrArg Subtype.val h) i))
      rw [this]
    · rintro ⟨s, hs⟩
      refine ⟨⟨⟨Submodule.span k (Set.range s), by rw [finrank_span_eq_card hs, Fintype.card_fin]⟩,
        fun i ↦ ⟨s i, Submodule.subset_span ⟨i, rfl⟩⟩, ?_⟩, rfl⟩
      exact LinearIndependent.of_comp (Submodule.span k (Set.range s)).subtype hs
  have count := Nat.card_congr (Equiv.ofBijective f f_bij)
  rw [Nat.card_sigma] at count
  have key : (Nat.card {U : Submodule k V // Module.finrank k U = j} : ℤ) *
      qFalling (Nat.card k) j j = qFalling (Nat.card k) (Module.finrank k V) j := by
    rw [← tuples V hj, ← count, Nat.cast_sum]
    have : ∀ U : {U : Submodule k V // Module.finrank k U = j},
        (Nat.card {t : Fin j → U.1 // LinearIndependent k t} : ℤ) = qFalling (Nat.card k) j j := by
      intro U
      rw [tuples U.1 (le_of_eq U.2.symm), U.2]
    simp [this, Nat.card_eq_fintype_card]
  have ne : qFalling (Nat.card k) j j ≠ 0 := by
    have hq : (1 : ℤ) < Nat.card k := by exact_mod_cast Finite.one_lt_card
    exact prod_ne_zero_iff.2 fun i hi ↦
      sub_ne_zero.2 (pow_right_strictMono₀ hq (mem_range.1 hi)).ne'
  rw [← gaussCount_mul_qFalling (Nat.card k) (Module.finrank k V) j] at key
  exact_mod_cast mul_right_cancel₀ ne key

section QBinomial

open Module Submodule

attribute [local instance low] Fintype.ofFinite

/-- In a covering pair `H ⋖ W`, every `x ∈ U ≤ W` is `h + c v` with `h ∈ U ∩ H`, for any
`v ∈ U` outside `H`. -/
lemma New.inf_sup_span_singleton_of_covBy {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {H W U : Submodule k V} (hHW : H ⋖ W) (hU : U ≤ W) {v : V} (hv : v ∈ U) (hvH : v ∉ H) :
    U ⊓ H ⊔ k ∙ v = U := by
  refine le_antisymm (sup_le inf_le_left (by simpa)) fun x hx ↦ ?_
  have lt : H < H ⊔ k ∙ v := left_lt_sup.2 (by simpa)
  have eqW : H ⊔ k ∙ v = W :=
    (hHW.eq_or_eq lt.le (sup_le hHW.le (by simpa using hU hv))).resolve_left lt.ne'
  obtain ⟨h, hh, z, hz, rfl⟩ := mem_sup.1 (eqW.symm ▸ hU hx : x ∈ H ⊔ k ∙ v)
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hz
  have : h ∈ U := by simpa using U.sub_mem hx (U.smul_mem c hv)
  exact mem_sup.2 ⟨h, ⟨this, hh⟩, c • v, smul_mem _ c (mem_span_singleton_self v), rfl⟩

lemma New.finrank_eq_finrank_inf_add_one_of_covBy {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {H W U : Submodule k V} (hHW : H ⋖ W) (hU : U ≤ W)
    (hUH : ¬U ≤ H) : finrank k U = finrank k ↥(U ⊓ H) + 1 := by
  obtain ⟨v, hv, hvH⟩ := SetLike.not_le_iff_exists.1 hUH
  have hvI : v ∉ U ⊓ H := fun h ↦ hvH h.2
  conv_lhs => rw [← inf_sup_span_singleton_of_covBy hHW hU hv hvH]
  exact finrank_sup_span_singleton hvI

open scoped Classical in
/-- `U ↦ U ⊓ H` is a bijection from the subspaces of `W` containing `v ∉ H` to those of `H`. -/
lemma New.sum_inf_eq_sum_of_covBy {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Fintype (Submodule k V)] {H W : Submodule k V} (hHW : H ⋖ W) {v : V} (hvW : v ∈ W)
    (hvH : v ∉ H) (f : Submodule k V → ℂ) :
    ∑ U : Submodule k V with v ∈ U ∧ U ≤ W, f (U ⊓ H) = ∑ U : Submodule k V with U ≤ H, f U := by
  refine sum_bij' (fun U _ ↦ U ⊓ H) (fun U _ ↦ U ⊔ k ∙ v) (fun U _ ↦ by simp)
    (fun U hU ↦ ?_) (fun U hU ↦ ?_) (fun U hU ↦ ?_) fun U _ ↦ rfl
  · have hUH : U ≤ H := by simpa using hU
    simpa using ⟨mem_sup_right (mem_span_singleton_self v), hUH.trans hHW.le, hvW⟩
  · obtain ⟨hv, hUW⟩ : v ∈ U ∧ U ≤ W := by simpa using hU
    exact inf_sup_span_singleton_of_covBy hHW hUW hv hvH
  · have hUH : U ≤ H := by simpa using hU
    change (U ⊔ k ∙ v) ⊓ H = U
    rw [sup_inf_assoc_of_le _ hUH,
      (disjoint_span_singleton_of_notMem hvH).symm.eq_bot, sup_bot_eq]

open scoped Classical in
/-- The q-binomial theorem over the subspaces of `W ≤ k^n`. -/
lemma New.q_binomial_submodule (n k : Type*) [Finite n] [Field k] [Finite k]
    (W : Submodule k (n → k)) (X : ℂ) :
    ∑ U : Submodule k (n → k) with U ≤ W, heckePolyCoeff X U =
      SiegelWeil.qPochhammer (Nat.card k) (finrank k W) X := by
  set q := Nat.card k
  set g : ℕ → ℂ := fun j ↦ (-X) ^ j * (q : ℂ) ^ j.choose 2 with hg
  -- subspaces of `k^n` inside `W` are the subspaces of `W`
  have transfer : ∑ U : Submodule k (n → k) with U ≤ W, heckePolyCoeff X U =
      ∑ U : Submodule k W, g (finrank k U) := by
    refine (sum_bij' (fun U _ ↦ U.map W.subtype) (fun U _ ↦ U.comap W.subtype)
      (fun U _ ↦ by simpa using map_subtype_le W U) (fun U _ ↦ mem_univ _)
      (fun U _ ↦ comap_map_eq_of_injective W.injective_subtype U) (fun U hU ↦ ?_)
      (fun U _ ↦ ?_)).symm
    · have hUW : U ≤ W := by simpa using hU
      rw [map_comap_subtype, inf_of_le_right hUW]
    · simp only [hg, heckePolyCoeff, finrank_map_subtype_eq, q]
  rw [transfer, ← sum_gaussCount q (finrank k W) X,
    ← sum_fiberwise_of_maps_to (g := fun U : Submodule k W ↦ finrank k U)
      (t := range (finrank k W + 1)) (fun U _ ↦ mem_range.2 (Nat.lt_succ_of_le U.finrank_le))]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ finrank k W := Nat.le_of_lt_succ (mem_range.1 hj)
  rw [sum_congr rfl (g := fun _ ↦ g j) (fun U hU ↦ by rw [(mem_filter.1 hU).2]), sum_const,
    nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    card_submodule_finrank k W j hj', hg]
  ring

end QBinomial

/-! ## Sums over an image grouped by fibres -/

/-- If `F (ψ t) / #(fibre through t) = G t / D` on a finite set `S` and `∑_S G = 0`, then
`∑_{ψ(S)} F = 0`. -/
lemma New.Variety.finsum_image_eq_zero_of_fibers {T C : Type*} {S : Set T} (hS : S.Finite)
    (ψ : T → C) {G : T → ℂ} {F : C → ℂ} {D : ℂ} (h_sum : ∑ᶠ t ∈ S, G t = 0)
    (h_ratio : ∀ t ∈ S, F (ψ t) / Nat.card {s ∈ S | ψ s = ψ t} = G t / D) :
    ∑ᶠ c ∈ ψ '' S, F c = 0 := by
  classical
  obtain ⟨S, rfl⟩ := hS.exists_finset_coe
  rw [finsum_mem_coe_finset] at h_sum
  rw [← coe_image, finsum_mem_coe_finset]
  set n : C → ℕ := fun c ↦ #(S.filter fun s ↦ ψ s = c) with hn
  have hcard : ∀ t, Nat.card {s ∈ (S : Set T) | ψ s = ψ t} = n (ψ t) := by
    intro t
    simp only [hn]
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (by simp))
  have npos : ∀ t ∈ S, (n (ψ t) : ℂ) ≠ 0 := fun t ht ↦
    Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨t, by simp [ht]⟩)
  have ratio : ∀ t ∈ S, F (ψ t) / n (ψ t) = G t / D := fun t ht ↦ by
    rw [← hcard]; exact h_ratio t ht
  by_cases hD : D = 0
  · refine sum_eq_zero fun c hc ↦ ?_
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hc
    have := ratio t ht
    rw [hD, div_zero, div_eq_zero_iff] at this
    exact this.resolve_right (npos t ht)
  · -- spreading each `F c` uniformly over its fibre
    have spread : ∑ c ∈ S.image ψ, F c = ∑ t ∈ S, F (ψ t) / n (ψ t) := by
      rw [← sum_fiberwise_of_maps_to (g := ψ) (t := S.image ψ)
        (fun t ht ↦ mem_image_of_mem ψ ht)]
      refine sum_congr rfl fun c hc ↦ ?_
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hc
      rw [sum_congr rfl (g := fun _ ↦ F (ψ t) / n (ψ t))
        (fun s hs ↦ by rw [(mem_filter.1 hs).2]), sum_const, nsmul_eq_mul]
      exact (mul_div_cancel₀ _ (npos t ht)).symm
    rw [spread, sum_congr rfl ratio, ← sum_div, h_sum, zero_div]

/-! ## Schur polynomials from the companion matrix -/

namespace New.Variety

open Polynomial

variable {a : ℕ}

/-- The matrix of multiplication by `X` modulo `X^a + ∑ c k X^k`, in the basis `1, …, X^(a-1)`. -/
def companionMat {R : Type*} [CommRing R] (c : Fin a → R) : Matrix (Fin a) (Fin a) R :=
  of fun k j ↦ if (j : ℕ) + 1 = a then -c k else if (k : ℕ) = j + 1 then 1 else 0

lemma companionMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : Fin a → R) :
    (companionMat c).map f = companionMat (f ∘ c) := by
  ext k j
  simp [companionMat, apply_ite f]

/-- `(1, x, …, x^(a-1))` is a left eigenvector with eigenvalue `x` when `x` is a root. -/
lemma vandermonde_mul_companionMat {R : Type*} [CommRing R] (r c : Fin a → R)
    (h : ∀ i, r i ^ a + ∑ k : Fin a, c k * r i ^ (k : ℕ) = 0) :
    vandermonde r * companionMat c = diagonal r * vandermonde r := by
  ext i j
  rw [diagonal_mul, mul_apply]
  simp only [companionMat, vandermonde_apply, of_apply]
  by_cases hj : (j : ℕ) + 1 = a
  · simp only [if_pos hj, mul_neg, sum_neg_distrib]
    rw [← pow_succ', hj]
    simp only [mul_comm (r i ^ _)]
    linear_combination -(h i)
  · have hj' : (j : ℕ) + 1 < a := by omega
    simp only [if_neg hj]
    rw [sum_eq_single (⟨j + 1, hj'⟩ : Fin a)]
    · simp [pow_succ']
    · intro k _ hk
      rw [if_neg (fun h' ↦ hk (Fin.ext h')), mul_zero]
    · simp

lemma vandermonde_mul_companionMat_pow {R : Type*} [CommRing R] (r c : Fin a → R)
    (h : ∀ i, r i ^ a + ∑ k : Fin a, c k * r i ^ (k : ℕ) = 0) (n : ℕ) :
    vandermonde r * companionMat c ^ n = diagonal (fun i ↦ r i ^ n) * vandermonde r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, vandermonde_mul_companionMat r c h, ← mul_assoc,
      diagonal_mul_diagonal]
    simp only [pow_succ]

variable (l : Fin a → ℕ) {R S : Type} [CommRing R] [CommRing S] (r : Fin a → R) (s : Multiset R)

/-- The Schur polynomial in the coefficients: column `j` is `C^(l j) e₀`, with `C` the generic
companion matrix, i.e. the coefficients of `X^(l j)` reduced modulo the generic monic polynomial. -/
noncomputable def genericSchur : MvPolynomial (Fin a) ℤ :=
  (of fun k j : Fin a ↦
    (companionMat (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin a) ℤ)) ^ l j) k ⟨0, j.pos⟩).det

/-- Evaluation at the coefficients of degree `< a` of `∏ t ∈ s, (X - t)`. -/
noncomputable def rootCoeffEval : MvPolynomial (Fin a) ℤ →ₐ[ℤ] R :=
  MvPolynomial.aeval (R := ℤ) fun i : Fin a ↦ (s.map fun t : R ↦ X - C t).prod.coeff i

lemma rootCoeffEval_map (f : R →+* S) (q : MvPolynomial (Fin a) ℤ) :
    rootCoeffEval (a := a) (s.map f) q = f (rootCoeffEval s q) := by
  have : f.comp (rootCoeffEval (a := a) s).toRingHom = (rootCoeffEval (a := a) (s.map f)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun n ↦ by simp) fun i ↦ ?_
    simp [rootCoeffEval, ← Polynomial.coeff_map, Polynomial.map_multiset_prod, Multiset.map_map,
      Function.comp_def]
  exact (RingHom.congr_fun this q).symm

/-- The bialternant formula: `s_l(r) · det (r i ^ j) = det (r i ^ l j)`. -/
lemma rootCoeffEval_genericSchur_mul_det :
    rootCoeffEval (univ.val.map r) (genericSchur l) * (vandermonde r).det =
      (of fun i j : Fin a ↦ r i ^ l j).det := by
  nontriviality R
  set p : R[X] := ((univ.val.map r).map fun t : R ↦ X - C t).prod with hp
  set c : Fin a → R := fun k ↦ p.coeff k with hc
  have p_eq : p = ∏ i, (X - C (r i)) := by
    rw [hp, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have deg : p.natDegree = a := by
    rw [p_eq, natDegree_finset_prod_X_sub_C_eq_card, card_univ, Fintype.card_fin]
  have monic : p.Monic := p_eq ▸ monic_prod_X_sub_C _ _
  have root : ∀ i, r i ^ a + ∑ k : Fin a, c k * r i ^ (k : ℕ) = 0 := by
    intro i
    have h0 : p.eval (r i) = 0 := by
      rw [p_eq, eval_prod]
      exact prod_eq_zero (mem_univ i) (by simp)
    have lead : p.coeff a = 1 := deg ▸ monic.coeff_natDegree
    rw [eval_eq_sum_range, deg, sum_range_succ, lead, one_mul,
      ← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * r i ^ k), add_comm] at h0
    exact h0
  set φ : MvPolynomial (Fin a) ℤ →ₐ[ℤ] R := rootCoeffEval (univ.val.map r) with hφ
  have hC : φ.mapMatrix (companionMat fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin a) ℤ)) =
      companionMat c := by
    refine (companionMat_map φ.toRingHom _).trans (congrArg companionMat (funext fun k ↦ ?_))
    simp [hφ, rootCoeffEval, hc, hp]
  rw [genericSchur, AlgHom.map_det, mul_comm, ← det_mul]
  congr 1
  ext i j
  have hM : ∀ k, φ ((companionMat (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin a) ℤ)) ^ l j) k
      ⟨0, j.pos⟩) = (companionMat c ^ l j) k ⟨0, j.pos⟩ := by
    intro k
    have := map_pow φ.mapMatrix (companionMat fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin a) ℤ))
      (l j)
    rw [hC] at this
    exact congrFun (congrFun this k) _
  rw [mul_apply]
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, of_apply, hM]
  rw [← mul_apply, vandermonde_mul_companionMat_pow r c root, diagonal_mul]
  simp [vandermonde_apply]

/-- Multiplying row `i` entrywise by `d` and summing over `i` multiplies the determinant by
`∑ d` (the first-order term of `det (A · diag (1 + ε d))`). -/
lemma sum_det_updateRow_mul {n A : Type*} [Fintype n] [DecidableEq n] [CommRing A]
    (M : Matrix n n A) (d : n → A) :
    ∑ i, (M.updateRow i fun j ↦ M i j * d j).det = M.det * ∑ j, d j := by
  have cof : ∀ i (w : n → A), (M.updateRow i w).det = ∑ j, M.adjugate j i * w j := by
    intro i w
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
    rfl
  simp only [cof]
  rw [Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have : ∑ i, M.adjugate j i * M i j = M.det := by
    rw [← mul_apply, adjugate_mul]
    simp
  rw [← this, sum_mul]
  exact sum_congr rfl fun i _ ↦ by ring

/-- Lagrange interpolation of `t ^ j`, `j < a`, at distinct nodes. -/
lemma sum_aeval_lagrange_basis_mul_C_pow {K : Type*} [Field K] (r : Fin a ↪ K) (t : K[X])
    (j : Fin a) :
    ∑ k : Fin a, aeval t (Lagrange.basis Finset.univ r k) * C (r k) ^ j.val = t ^ j.val := by
  have interp : (X : K[X]) ^ j.val = ∑ k, C (r k ^ j.val) * Lagrange.basis univ r k := by
    have := Lagrange.eq_interpolate (s := univ) (v := r) (f := X ^ j.val) r.injective.injOn
      (by rw [degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast j.isLt)
    simpa [Lagrange.interpolate_apply] using this
  have := congrArg (aeval t) interp
  simpa [mul_comm] using this.symm

/-- `∑ᵢ Lᵢ(X rᵢ) s_l(r₁, …, X rᵢ, …, r_a) = s_l(r) ∑ⱼ X^(l j)`. -/
lemma sum_lagrange_smul_rootCoeffEval {K : Type} [Field K] (l : Fin a → ℕ) (r : Fin a ↪ K) :
    ∑ i : Fin a, aeval (X * C (r i)) (Lagrange.basis Finset.univ r i) •
        rootCoeffEval (univ.val.map fun k : Fin a ↦ (if k = i then X else 1) * C (r k))
          (genericSchur l) =
      C (rootCoeffEval (univ.val.map r) (genericSchur l)) * ∑ j : Fin a, X ^ l j := by
  set V : Matrix (Fin a) (Fin a) K[X] := vandermonde (C ∘ r) with hV
  set A : Matrix (Fin a) (Fin a) K[X] := of fun k j ↦ C (r k) ^ l j with hA
  refine mul_right_cancel₀ (b := V.det)
    (det_vandermonde_ne_zero_iff.2 (C_injective.comp r.injective)) ?_
  have base : C (rootCoeffEval (univ.val.map r) (genericSchur l)) * V.det = A.det := by
    have := rootCoeffEval_genericSchur_mul_det l (C ∘ r : Fin a → K[X])
    rw [← Multiset.map_map, rootCoeffEval_map] at this
    exact this
  have term : ∀ i : Fin a, aeval (X * C (r i)) (Lagrange.basis univ r i) •
      rootCoeffEval (univ.val.map fun k : Fin a ↦ (if k = i then X else 1) * C (r k))
        (genericSchur l) * V.det = (A.updateRow i fun j ↦ A i j * X ^ l j).det := by
    intro i
    set x : Fin a → K[X] := fun k ↦ (if k = i then X else 1) * C (r k) with hx
    -- Lagrange: the row of powers of `X * r i` is a combination of the rows of `V`
    have row : vandermonde x = V.updateRow i
        (∑ k, aeval (X * C (r i)) (Lagrange.basis univ r k) • V k) := by
      ext k j : 1
      by_cases hk : k = i
      · subst hk
        rw [updateRow_self, vandermonde_apply, Finset.sum_apply]
        simp only [hV, Pi.smul_apply, vandermonde_apply, Function.comp_apply, smul_eq_mul,
          sum_aeval_lagrange_basis_mul_C_pow, hx, if_true]
      · rw [updateRow_ne hk]
        simp [hV, hx, hk, vandermonde_apply]
    have rowA : (of fun k j : Fin a ↦ x k ^ l j) = A.updateRow i fun j ↦ A i j * X ^ l j := by
      ext k j : 1
      by_cases hk : k = i
      · subst hk
        simp [hx, hA, mul_pow]
        try ring
      · simp [updateRow_ne hk, hx, hA, hk]
    have detx : (vandermonde x).det =
        aeval (X * C (r i)) (Lagrange.basis univ r i) • V.det := by
      rw [row, det_updateRow_sum]
    rw [smul_mul_assoc, ← mul_smul_comm, ← detx, rootCoeffEval_genericSchur_mul_det, rowA]
  rw [sum_mul, sum_congr rfl fun i _ ↦ term i, sum_det_updateRow_mul, ← base]
  ring

/-! ## Extracting coefficients from vanishing linear forms -/

open NumberField

/-- A polynomial vanishing on the images `M n` of all integer vectors `n`, block by block, is zero
when `M` has a right inverse. -/
lemma eq_zero_of_eval_mulVec_nat {ι σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ]
    (M : Matrix σ τ ℂ) (B : Matrix τ σ ℂ) (hMB : M * B = 1) (P : MvPolynomial (ι × σ) ℂ)
    (h : ∀ n : ι → τ → ℕ,
      MvPolynomial.eval (fun p ↦ (M *ᵥ fun t ↦ (n p.1 t : ℂ)) p.2) P = 0) : P = 0 := by
  set sub : ι × σ → MvPolynomial (ι × τ) ℂ :=
    fun p ↦ ∑ t, MvPolynomial.C (M p.2 t) * MvPolynomial.X (p.1, t) with hsub
  have eval_sub : ∀ x : ι × τ → ℂ, MvPolynomial.eval x (MvPolynomial.bind₁ sub P) =
      MvPolynomial.eval (fun p ↦ (M *ᵥ fun t ↦ x (p.1, t)) p.2) P := by
    intro x
    simp only [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe]
    rw [MvPolynomial.aeval_bind₁]
    congr 2
    funext p
    simp [hsub, mulVec, dotProduct]
  have hQ : MvPolynomial.bind₁ sub P = 0 := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → ℂ))
      (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
    choose z hz using fun p : ι × τ ↦ hx p (Set.mem_univ p)
    rw [map_zero, ← _root_.funext hz, eval_sub]
    exact h fun i t ↦ z (i, t)
  refine MvPolynomial.funext fun v ↦ ?_
  have := congrArg (MvPolynomial.eval fun p : ι × τ ↦ (B *ᵥ fun s ↦ v (p.1, s)) p.2) hQ
  rw [eval_sub, map_zero] at this
  rw [map_zero, ← this]
  congr 2
  funext p
  simp [mulVec_mulVec, hMB]

/-- The functions `α ↦ σ (2 α i)` on `(𝓞 E)^ι` are algebraically independent over `ℂ`. -/
lemma algebraicIndependent_embedding_two_mul {ι E : Type*} [Field E] [NumberField E] :
    AlgebraicIndependent ℂ fun (p : ι × (E →+* ℂ)) (α : ι → 𝓞 E) ↦ p.2 (2 * α p.1 : 𝓞 E) := by
  classical
  -- `M` is twice the matrix `σ (ω k)` of the conjugates of an integral basis; it is invertible
  set M : Matrix (E →+* ℂ) (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) ℂ :=
    of fun σ k ↦ 2 * σ (algebraMap (𝓞 E) E (RingOfIntegers.basis E k)) with hM
  set b := NumberField.canonicalEmbedding.latticeBasis E with hb
  set B : Matrix (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) (E →+* ℂ) ℂ :=
    of fun k σ ↦ b.repr (Pi.single σ (1 / 2)) k with hB
  have hMB : M * B = 1 := by
    ext σ τ
    have entry : ∀ k, b k σ = σ (algebraMap (𝓞 E) E (RingOfIntegers.basis E k)) := fun k ↦ by
      simp [hb, integralBasis_apply]
    have := congrFun (b.sum_repr (Pi.single τ (1 / 2 : ℂ))) σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, entry] at this
    have key : (M * B) σ τ = 2 * (Pi.single τ (1 / 2 : ℂ) : (E →+* ℂ) → ℂ) σ := by
      rw [← this, mul_apply, mul_sum]
      exact sum_congr rfl fun k _ ↦ by simp [hM, hB]; ring
    rw [key, one_apply, Pi.single_apply]
    split_ifs <;> ring
  refine algebraicIndependent_iff.2 fun P hP ↦ eq_zero_of_eval_mulVec_nat M B hMB P fun n ↦ ?_
  set α : ι → 𝓞 E := fun i ↦ ∑ k, (n i k : 𝓞 E) * RingOfIntegers.basis E k with hα
  have h0 : MvPolynomial.aeval (fun p : ι × (E →+* ℂ) ↦ p.2 (2 * α p.1 : 𝓞 E)) P = 0 := by
    simpa [MvPolynomial.comp_aeval_apply] using congrArg (Pi.evalAlgHom ℂ (fun _ ↦ ℂ) α) hP
  rw [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, ← h0]
  congr 2
  funext p
  simp only [mulVec, dotProduct, hM, of_apply, hα, map_mul, map_sum, map_natCast, map_ofNat,
    mul_sum]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Padding a monomial of degree at most `#ι` with the neutral value to a product over `ι`. -/
lemma exists_prod_eq_prod_pow {ι β A : Type*} [Fintype ι] [CommMonoid A] (g : Fin a → β) (b₀ : β)
    (e : β → A) (h₀ : e b₀ = 1) (d : Fin a → ℕ) (h : ∑ k, d k ≤ Fintype.card ι) :
    ∃ κ : ι → β, ∏ i, e (κ i) = ∏ k, e (g k) ^ d k := by
  classical
  obtain ⟨φ⟩ : Nonempty ((Σ k : Fin a, Fin (d k)) ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sigma] using h)
  refine ⟨Function.extend φ (fun p ↦ g p.1) fun _ ↦ b₀, ?_⟩
  calc ∏ i, e (Function.extend φ (fun p ↦ g p.1) (fun _ ↦ b₀) i)
      = ∏ i ∈ univ.map φ, e (Function.extend φ (fun p ↦ g p.1) (fun _ ↦ b₀) i) := by
        refine (prod_subset (subset_univ _) fun i _ hi ↦ ?_).symm
        rw [Function.extend_apply' _ _ _ (by simpa using hi), h₀]
    _ = ∏ p : Σ k : Fin a, Fin (d k), e (g p.1) := by
        rw [prod_map]
        simp [φ.injective.extend_apply]
    _ = ∏ k, e (g k) ^ d k := by
        rw [Fintype.prod_sigma]
        simp

/-- `∏ t ∈ s, (1 - z t)` as a polynomial in `z`. -/
lemma prod_one_sub_mul_eq_sum_esymm {A : Type*} [CommRing A] (s : Multiset A) (z : A) :
    (s.map fun t ↦ 1 - z * t).prod =
      ∑ m ∈ range (Multiset.card s + 1), (-1) ^ m * s.esymm m * z ^ m := by
  have := congrArg (Polynomial.eval 1)
    (Multiset.prod_X_add_C_eq_sum_esymm (s.map fun t ↦ (-z) * t))
  simp only [eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_add, eval_X, eval_C,
    eval_finsetSum, eval_mul, eval_pow, one_pow, mul_one, Multiset.card_map] at this
  simp only [neg_mul, ← sub_eq_add_neg] at this
  rw [this]
  refine sum_congr rfl fun m _ ↦ ?_
  have h := Multiset.pow_smul_esymm (-z) m s
  simp only [smul_eq_mul, neg_mul] at h
  rw [← h, neg_pow]
  ring

/-- A linear form that kills the generating products `j ↦ ∏ (1 - c (i,σ) α · t)` for all `α`, with
algebraically independent `c`, kills the products over `σ` of polynomials of degree `≤ #ι` in the
coefficients of `∏ t ∈ x j σ, (X - t)`. -/
lemma map_prod_rootCoeffEval_eq_zero {ι S K R J A : Type*} [Fintype ι] [Fintype S] [Field K]
    {R : Type} [CommRing R] [Algebra K R] {q : S → MvPolynomial (Fin a) ℤ}
    (h_deg : ∀ σ : S, (q σ).totalDegree ≤ Fintype.card ι) {c : ι × S → A → K}
    (hc : AlgebraicIndependent K c) {x : J → S → Multiset R}
    (hx : ∀ (j : J) (σ : S), (x j σ).card = a) (L : (J → R) →ₗ[K] K)
    (hL : ∀ α : A, L (fun j : J ↦
      ∏ i : ι, ∏ σ : S, ((x j σ).map fun t : R ↦ 1 - algebraMap K R (c (i, σ) α) * t).prod) = 0) :
    L (fun j : J ↦ ∏ σ : S, rootCoeffEval (x j σ) (q σ)) = 0 := by
  classical
  -- `e σ k j` is the coefficient of `z^k` in `∏ t ∈ x j σ, (1 - z t)`
  set e : S → Fin (a + 1) → J → R := fun σ k j ↦ (-1) ^ (k : ℕ) * (x j σ).esymm k with he
  have e0 : ∀ σ, e σ 0 = 1 := fun σ ↦ by funext j; simp [he, Multiset.esymm]
  set T : (ι × S → Fin (a + 1)) → J → R := fun d ↦ ∏ p, e p.2 (d p) with hT
  -- every coefficient of the generating polynomial is zero
  have coeff_zero : ∀ d, L (T d) = 0 := by
    intro d₀
    set expo : (ι × S → Fin (a + 1)) → (ι × S →₀ ℕ) :=
      fun d ↦ Finsupp.equivFunOnFinite.symm fun p ↦ (d p : ℕ) with hexpo
    have expo_inj : Function.Injective expo := fun d d' h ↦
      _root_.funext fun p ↦ Fin.ext (DFunLike.congr_fun h p)
    set P : MvPolynomial (ι × S) K := ∑ d, MvPolynomial.monomial (expo d) (L (T d)) with hP
    have P_eval : MvPolynomial.aeval c P = 0 := by
      funext α
      have at_α : MvPolynomial.aeval c P α = MvPolynomial.aeval (fun p ↦ c p α) P := by
        simpa using MvPolynomial.comp_aeval_apply (f := c) (Pi.evalAlgHom K (fun _ ↦ K) α) P
      have gen : (fun j : J ↦ ∏ i : ι, ∏ σ : S,
            ((x j σ).map fun t : R ↦ 1 - algebraMap K R (c (i, σ) α) * t).prod) =
          ∑ d : ι × S → Fin (a + 1), (∏ p, c p α ^ (d p : ℕ)) • T d := by
        funext j
        have vieta : ∀ p : ι × S,
            ((x j p.2).map fun t : R ↦ 1 - algebraMap K R (c p α) * t).prod =
              ∑ k : Fin (a + 1), algebraMap K R (c p α) ^ (k : ℕ) * e p.2 k j := by
          intro p
          rw [prod_one_sub_mul_eq_sum_esymm, hx,
            ← Fin.sum_univ_eq_sum_range (fun m ↦
              (-1) ^ m * (x j p.2).esymm m * algebraMap K R (c p α) ^ m)]
          exact sum_congr rfl fun k _ ↦ mul_comm _ _
        rw [← Fintype.prod_prod_type' fun i σ ↦
          ((x j σ).map fun t : R ↦ 1 - algebraMap K R (c (i, σ) α) * t).prod]
        simp only [Prod.mk.eta, vieta]
        rw [Fintype.prod_sum, Finset.sum_apply]
        refine sum_congr rfl fun d _ ↦ ?_
        simp only [prod_mul_distrib, Pi.smul_apply, Algebra.smul_def, map_prod, map_pow, hT,
          Finset.prod_apply]
      rw [at_α, Pi.zero_apply, ← hL α, gen, map_sum, map_sum]
      refine sum_congr rfl fun d _ ↦ ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, map_smul,
        smul_eq_mul, Algebra.algebraMap_self_apply, mul_comm]
      simp [hexpo]
    have P0 : P = 0 := hc.eq_zero_of_aeval_eq_zero P P_eval
    have := congrArg (·.coeff (expo d₀)) P0
    simpa [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, expo_inj.eq_iff] using this
  -- expand each `q σ` in the elementary functions
  set g : Fin a → Fin (a + 1) := fun k ↦ ⟨a - k, by omega⟩ with hg
  have expand : ∀ σ, (fun j ↦ rootCoeffEval (x j σ) (q σ)) =
      ∑ m ∈ (q σ).support, (q σ).coeff m • ∏ k : Fin a, e σ (g k) ^ m k := by
    intro σ
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, Pi.pow_apply, rootCoeffEval,
      MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
    refine sum_congr rfl fun m _ ↦ ?_
    rw [zsmul_eq_mul]
    congr 1
    refine prod_congr rfl fun k _ ↦ ?_
    congr 1
    rw [Multiset.prod_X_sub_C_coeff _ (by rw [hx]; exact k.2.le), hx]
  have prod_eq : (fun j : J ↦ ∏ σ : S, rootCoeffEval (x j σ) (q σ)) =
      ∏ σ : S, fun j ↦ rootCoeffEval (x j σ) (q σ) := by
    funext j; rw [Finset.prod_apply]
  rw [prod_eq, prod_congr rfl fun σ _ ↦ expand σ, prod_univ_sum, map_sum]
  refine sum_eq_zero fun m hm ↦ ?_
  have hm' := Fintype.mem_piFinset.1 hm
  have deg : ∀ σ, ∑ k, m σ k ≤ Fintype.card ι := fun σ ↦ by
    have := (MvPolynomial.le_totalDegree (hm' σ)).trans (h_deg σ)
    rwa [Finsupp.sum_fintype _ _ fun _ ↦ rfl] at this
  choose κ hκ using fun σ ↦ exists_prod_eq_prod_pow g 0 (e σ) (e0 σ) (m σ) (deg σ)
  have : ∏ σ, ∏ k : Fin a, e σ (g k) ^ m σ k = T fun p ↦ κ p.2 p.1 := by
    simp only [← hκ, hT, Fintype.prod_prod_type_right]
  rw [prod_smul, this, map_zsmul, coeff_zero, smul_zero]

end New.Variety
