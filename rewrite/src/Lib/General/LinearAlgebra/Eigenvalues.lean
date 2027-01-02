import Lib.General.Groups.CongruenceSubgroups
import Lib.General.LinearAlgebra.HermitianMatrices

/-!
# Eigenvalues: power sums, common eigenvectors, trace identities, Amitsur, Sylvester

Eigenvalues are the roots of the characteristic polynomial. Multisets of numbers are recovered from
their power sums by interpolation. Common eigenvectors come from splitting the space into the
generalised eigenspaces of one matrix. Amitsur's theorem is a factorisation of
`det (1 - t ρ(w))` modulo `tᵉ`. Sylvester's law compares dimensions of coordinate subspaces.
-/

/-! ## Traces of powers as power sums of eigenvalues -/

section PowerSums

open Matrix Polynomial IsAlgClosed

namespace New

variable {k n : Type*} [Field k] [IsAlgClosed k] [Fintype n] [DecidableEq n] (A : Matrix n n k)

/-- `det q(-A) = ∏ q(-x)` over the eigenvalues `x`: a double product over the roots of `q` and of
the characteristic polynomial, taken in the two orders. -/
lemma det_aeval_neg_eq_prod_roots (q : k[X]) :
    (aeval (-A) q).det = (A.charpoly.roots.map fun a : k ↦ q.eval (-a)).prod := by
  let D : k[X] →* k :=
    (detMonoidHom : Matrix n n k →* k).comp (aeval (-A) : k[X] →ₐ[k] Matrix n n k)
  have hD : ∀ p : k[X], D p = (aeval (-A) p).det := fun _ ↦ rfl
  have card : A.charpoly.roots.card = Fintype.card n := by
    rw [splits_iff_card_roots.1 (IsAlgClosed.splits A.charpoly), charpoly_natDegree_eq_dim]
  have cp : ∀ t : k, A.charpoly.eval t = (A.charpoly.roots.map fun x ↦ t - x).prod :=
    fun t ↦ (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic (charpoly_monic A) t
  have hq : q = C q.leadingCoeff * (q.roots.map fun r ↦ X - C r).prod :=
    (IsAlgClosed.splits q).eq_prod_roots
  have factor : ∀ r : k, D (X - C r) = (A.charpoly.roots.map fun x ↦ -x - r).prod := by
    intro r
    have e : aeval (-A) (X - C r) = scalar n (-r) - A := by
      rw [map_sub, aeval_X, aeval_C, map_neg]
      change -A - algebraMap k (Matrix n n k) r = -(algebraMap k (Matrix n n k) r) - A
      abel
    rw [hD, e, ← eval_charpoly, cp]
    exact congrArg _ (Multiset.map_congr rfl fun x _ ↦ by ring)
  have const : D (C q.leadingCoeff) = q.leadingCoeff ^ Fintype.card n := by
    rw [hD, aeval_C, algebraMap_eq_diagonal, det_diagonal]
    simp
  have left : D q = q.leadingCoeff ^ Fintype.card n *
      (q.roots.map fun r ↦ (A.charpoly.roots.map fun x ↦ -x - r).prod).prod := by
    conv_lhs => rw [hq]
    rw [map_mul, const, map_multiset_prod, Multiset.map_map]
    exact congrArg _ (congrArg _ (Multiset.map_congr rfl fun r _ ↦ factor r))
  have value : ∀ a : k, q.eval (-a) = q.leadingCoeff * (q.roots.map fun r ↦ -a - r).prod := by
    intro a
    conv_lhs => rw [hq]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    exact congrArg _ (congrArg _ (Multiset.map_congr rfl fun r _ ↦ by simp))
  rw [← hD, left, Multiset.map_congr rfl fun a _ ↦ value a, Multiset.prod_map_mul,
    Multiset.map_const', Multiset.prod_replicate, card, Multiset.prod_map_prod_map]

/-- `tr A^m` is the `m`-th power sum of the eigenvalues. -/
lemma trace_pow_eq_sum_roots (m : ℕ) :
    (A ^ m).trace = (A.charpoly.roots.map fun a : k ↦ a ^ m).sum := by
  have charpoly_pow :
      (A ^ m).charpoly = ((A.charpoly.roots.map (· ^ m)).map fun a ↦ X - C a).prod := by
    refine Polynomial.funext fun t ↦ ?_
    have e : aeval (-A) (C t - (-X) ^ m) = scalar n t - A ^ m := by
      rw [map_sub, map_pow, map_neg, aeval_X, neg_neg, aeval_C]
      rfl
    have h := det_aeval_neg_eq_prod_roots A (C t - (-X) ^ m)
    rw [e, ← eval_charpoly] at h
    rw [h, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun a _ ↦ by simp)
  rw [trace_eq_sum_roots_charpoly, charpoly_pow, roots_multiset_prod_X_sub_C]

/-- Distinct nodes: a weight vector orthogonal to all powers of the nodes vanishes, by testing
against interpolation polynomials. -/
lemma eq_zero_of_forall_sum_mul_pow {K ι : Type*} [Field K] [Fintype ι] {x : ι → K}
    (hx : Function.Injective x) (w : ι → K) (h : ∀ m : ℕ, ∑ i, w i * x i ^ m = 0) : w = 0 := by
  classical
  have all : ∀ p : K[X], ∑ i, w i * p.eval (x i) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [eval_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
    | monomial m a =>
      simp only [eval_monomial, mul_left_comm (w _)]
      rw [← Finset.mul_sum, h m, mul_zero]
  funext i
  have hi := all (∏ j ∈ Finset.univ.erase i, (X - C (x j)))
  rw [Finset.sum_eq_single i] at hi
  · refine (mul_eq_zero.1 hi).resolve_right ?_
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.2 ?_
    intro j hj
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun e ↦ (Finset.mem_erase.1 hj).1 (hx e).symm
  · intro j _ hj
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩), mul_zero]
    rw [eval_sub, eval_X, eval_C, sub_self]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Traces of powers determine the characteristic polynomial in characteristic zero. -/
lemma charpoly_eq_mul_of_trace_pow_add [CharZero k] {r ι : Type*} [Fintype r] [DecidableEq r]
    {B : Matrix r r k} (S : Finset ι) (α : ι → k)
    (h_trace : ∀ m : ℕ, (A ^ m).trace = (B ^ m).trace + ∑ e ∈ S, α e ^ m) :
    A.charpoly = B.charpoly * ∏ e ∈ S, (X - C (α e)) := by
  classical
  set s := A.charpoly.roots with hs
  set t := B.charpoly.roots + S.val.map α with ht
  have power : ∀ m : ℕ, (s.map (· ^ m)).sum = (t.map (· ^ m)).sum := by
    intro m
    rw [hs, ← trace_pow_eq_sum_roots, h_trace, trace_pow_eq_sum_roots, ht, Multiset.map_add,
      Multiset.sum_add, Multiset.map_map]
    rfl
  set T := (s + t).toFinset with hT
  have expand : ∀ u : Multiset k, u ≤ s + t → ∀ m : ℕ,
      (u.map (· ^ m)).sum = ∑ x ∈ T, (u.count x : k) * x ^ m := by
    intro u hu m
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset (fun x hx ↦ ?_) fun x _ hx ↦ ?_
    · rw [hT, Multiset.mem_toFinset]
      exact Multiset.mem_of_le hu (Multiset.mem_toFinset.1 hx)
    · rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 hx), Nat.cast_zero, zero_mul]
  have zero : (fun x : T ↦ (s.count x.1 : k) - (t.count x.1 : k)) = 0 := by
    refine eq_zero_of_forall_sum_mul_pow (x := fun x : T ↦ x.1) Subtype.val_injective _ fun m ↦ ?_
    rw [Finset.sum_coe_sort T fun x ↦ ((s.count x : k) - (t.count x : k)) * x ^ m]
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← expand s (Multiset.le_add_right _ _), ← expand t (Multiset.le_add_left _ _), power,
      sub_self]
  have roots : s = t := by
    refine Multiset.ext.2 fun x ↦ ?_
    by_cases hx : x ∈ T
    · have h := congrFun zero ⟨x, hx⟩
      exact_mod_cast sub_eq_zero.1 h
    · rw [hT, Multiset.mem_toFinset, Multiset.mem_add, not_or] at hx
      rw [Multiset.count_eq_zero.2 hx.1, Multiset.count_eq_zero.2 hx.2]
  rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic (charpoly_monic A), ← hs, roots, ht,
    Multiset.map_add, Multiset.prod_add,
    ← (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic (charpoly_monic B),
    Multiset.map_map]
  rfl

end New

end PowerSums

lemma New.det_one_sub_smul_eq_prod_roots_of_isAlgClosed {k ι : Type*} [Field k] [IsAlgClosed k]
    [Fintype ι] [DecidableEq ι] (N : Matrix ι ι k) (c : k) :
    (1 - c • N).det = (N.charpoly.roots.map fun x : k ↦ 1 - c * x).prod := by
  have e : Polynomial.aeval (-N) (1 + Polynomial.C c * Polynomial.X) = 1 - c • N := by
    rw [map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← Algebra.smul_def,
      smul_neg, sub_eq_add_neg]
  rw [← e, New.det_aeval_neg_eq_prod_roots]
  exact congrArg _ (Multiset.map_congr rfl fun x _ ↦ by simp [sub_eq_add_neg])

lemma New.det_one_sub_smul_eq_prod_roots {ι : Type*} [Fintype ι] [DecidableEq ι] (N : Matrix ι ι ℂ)
    (c : ℂ) :
    (1 - c • N).det = (N.charpoly.roots.map fun x : ℂ ↦ 1 - c * x).prod :=
  New.det_one_sub_smul_eq_prod_roots_of_isAlgClosed N c

/-! ## The trace of an idempotent matrix -/

/-- `p = B C` with `C B = 1`, the columns of `B` a basis of the image; then `tr BC = tr CB`. -/
lemma New.trace_eq_rank_of_isIdempotentElem {k n : Type*} [Field k] [Fintype n] [DecidableEq n]
    {p : Matrix n n k} (hp : IsIdempotentElem p) : p.trace = p.rank := by
  let W := LinearMap.range p.mulVecLin
  let β := Module.finBasis k W
  let B : Matrix n (Fin (Module.finrank k W)) k := Matrix.of fun i j ↦ (β j : n → k) i
  let v : n → W := fun l ↦ ⟨p.mulVec (Pi.single l 1), Pi.single l 1, rfl⟩
  let C : Matrix (Fin (Module.finrank k W)) n k := Matrix.of fun j l ↦ β.repr (v l) j
  have hBC : B * C = p := by
    ext i l
    have h := congrArg (fun w : W ↦ (w : n → k) i) (β.sum_repr (v l))
    simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, v, Matrix.mulVec_single_one, Matrix.col_apply] at h
    rw [Matrix.mul_apply, ← h]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [B, C, v, Matrix.of_apply, Matrix.mulVec_single_one]
      ring
  have hpB : p * B = B := by
    ext i j
    obtain ⟨w, hw⟩ := (β j).2
    have h : p.mulVec (β j : n → k) = (β j : n → k) := by
      rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hp.eq]
    exact congrFun h i
  have inj : Function.Injective B.mulVec := by
    rw [Matrix.mulVec_injective_iff]
    exact β.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hCB : C * B = 1 := by
    have fix : ∀ x, (C * B).mulVec x = x := by
      intro x
      apply inj
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hBC, hpB]
    ext i j
    have h := congrFun (fix (Pi.single j 1)) i
    rw [Matrix.mulVec_single_one] at h
    simpa [Matrix.one_apply, Pi.single_apply] using h
  have h : p.trace = (C * B).trace := by
    conv_lhs => rw [← hBC]
    exact Matrix.trace_mul_comm B C
  rw [h, hCB, Matrix.trace_one, Fintype.card_fin]
  rfl

/-! ## Sorting by adjacent swaps and common eigenvectors -/

section CommonEigenvectors

/-- Sorting by adjacent swaps: the potential `∑ position × rank` strictly drops at each swap of an
increasing pair, so its minimiser is sorted. -/
lemma New.exists_antitone_of_swap {α : Type*} {N : ℕ} [LinearOrder α] (f : Fin N → α)
    (P : Equiv.Perm (Fin N) → Prop) (h_exists : ∃ σ : Equiv.Perm (Fin N), P σ)
    (h_swap : ∀ (σ : Equiv.Perm (Fin N)) (i j : Fin N), i ⋖ j → f (σ i) < f (σ j) → P σ →
      P (σ * Equiv.swap i j)) :
    ∃ σ : Equiv.Perm (Fin N), P σ ∧ Antitone (f ∘ σ) := by
  classical
  let rank : α → ℕ := fun a ↦ (Finset.univ.filter fun q : Fin N ↦ f q < a).card
  let Φ : Equiv.Perm (Fin N) → ℕ := fun σ ↦ ∑ p : Fin N, (p : ℕ) * rank (f (σ p))
  obtain ⟨τ, hτ, hmin⟩ := Set.exists_min_image {σ | P σ} Φ (Set.toFinite _) h_exists
  refine ⟨τ, hτ, (antitone_iff_forall_covBy _).2 fun i j hij ↦ le_of_not_gt fun hlt ↦ ?_⟩
  have next : (j : ℕ) = i + 1 := by
    obtain ⟨h1, h2⟩ := hij
    have h1' : (i : ℕ) < j := h1
    by_contra hne
    exact h2 (c := ⟨i + 1, by omega⟩) (Fin.lt_def.2 (by simp)) (Fin.lt_def.2 (by simp; omega))
  have hlt' : f (τ i) < f (τ j) := hlt
  have rank_lt : rank (f (τ i)) < rank (f (τ j)) := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq ↦ ?_).2 ⟨τ i, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq.trans hlt'
    · simpa using hlt'
    · simp
  have drop : Φ (τ * Equiv.swap i j) < Φ τ := by
    have pair : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    simp only [Φ]
    rw [← Finset.sum_sdiff pair, ← Finset.sum_sdiff pair, Finset.sum_pair hij.ne,
      Finset.sum_pair hij.ne]
    have rest : ∑ p ∈ Finset.univ \ {i, j}, (p : ℕ) * rank (f ((τ * Equiv.swap i j) p))
        = ∑ p ∈ Finset.univ \ {i, j}, (p : ℕ) * rank (f (τ p)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp.2.1 hp.2.2]
    rw [rest, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right, next]
    refine Nat.add_lt_add_left ?_ _
    rw [Nat.add_mul, Nat.add_mul, one_mul, one_mul]
    omega
  exact (hmin _ (h_swap τ i j hij hlt hτ)).not_gt drop

open Finsupp Module Submodule LinearMap

universe u

variable {k W : Type*} {ι : Sort*} [Field k] [IsAlgClosed k] [AddCommGroup W] [Module k W]
  (φ : ι → End k W) {S : Submodule k W} [Module.Finite k S]

/-- Commuting matrices: split by the generalised eigenspaces of one of them until each has a single
eigenvalue, then descend to a smallest invariant subspace. -/
lemma New.exists_eigen_of_commute_finrank {K : Type*} [Field K] [IsAlgClosed K] {J : Sort*}
    (d : ℕ) : ∀ (E : Type u) [AddCommGroup E] [Module K E] [FiniteDimensional K E],
    finrank K E = d → ∀ T : J → End K E, (∀ m n, Commute (T m) (T n)) →
    ∀ U : Submodule K E, U ≠ ⊤ → ∃ χ : J → K,
      ¬(⨅ m, End.maxGenEigenspace (T m) (χ m)) ≤ U ∧ ∃ x : E, x ≠ 0 ∧ ∀ m, T m x = χ m • x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro E _ _ _ hd T hT U hU
    classical
    by_cases single : ∀ m, ∃ μ : K, End.maxGenEigenspace (T m) μ = ⊤
    · choose χ hχ using single
      refine ⟨χ, fun h ↦ hU (top_le_iff.1 (le_trans (le_iInf fun m ↦ (hχ m).ge) h)), ?_⟩
      have nontriv : (⊤ : Submodule K E) ≠ ⊥ := fun h ↦
        hU (top_le_iff.1 (h.le.trans bot_le))
      let Q : ℕ → Prop := fun e ↦ ∃ V : Submodule K E, V ≠ ⊥ ∧ (∀ m, ∀ x ∈ V, T m x ∈ V) ∧
        finrank K V = e
      have hQ : ∃ e, Q e := ⟨_, ⊤, nontriv, fun _ _ _ ↦ mem_top, rfl⟩
      obtain ⟨V, hV, inv, hdim⟩ := Nat.find_spec hQ
      obtain ⟨w, hwV, hw⟩ := (Submodule.ne_bot_iff V).1 hV
      have eig : ∀ x ∈ V, ∀ m, T m x = χ m • x := by
        intro x hx m
        set N : End K E := T m - χ m • 1 with hN
        have Ninv : ∀ y ∈ V, N y ∈ V := fun y hy ↦ V.sub_mem (inv m y hy) (V.smul_mem _ hy)
        have Ncomm : ∀ n y, N (T n y) = T n (N y) := by
          intro n y
          have h := LinearMap.congr_fun (hT m n).eq y
          rw [Module.End.mul_apply, Module.End.mul_apply] at h
          simp only [hN, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            map_sub, map_smul, h]
        set V' : Submodule K E := V ⊓ LinearMap.ker N with hV'
        have V'ne : V' ≠ ⊥ := by
          have nil : ∃ e : ℕ, (N ^ e) w = 0 :=
            (End.mem_maxGenEigenspace _ _ _).1 ((hχ m).ge mem_top)
          have pos : Nat.find nil ≠ 0 := fun h ↦ by
            have h0 := Nat.find_spec nil
            rw [h, pow_zero, Module.End.one_apply] at h0
            exact hw h0
          obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero pos
          have stay : ∀ j : ℕ, (N ^ j) w ∈ V := by
            intro j
            induction j with
            | zero => simpa using hwV
            | succ j ihj =>
              rw [pow_succ', Module.End.mul_apply]
              exact Ninv _ ihj
          refine (Submodule.ne_bot_iff V').2 ⟨(N ^ e) w, ⟨stay e, ?_⟩,
            Nat.find_min nil (by omega)⟩
          have h0 := Nat.find_spec nil
          rw [he, pow_succ', Module.End.mul_apply] at h0
          exact h0
        have V'inv : ∀ n, ∀ y ∈ V', T n y ∈ V' := by
          intro n y hy
          refine ⟨inv n y hy.1, ?_⟩
          change N (T n y) = 0
          rw [Ncomm, show N y = 0 from hy.2, map_zero]
        have le : finrank K V ≤ finrank K V' := by
          rw [hdim]
          exact Nat.find_min' hQ ⟨V', V'ne, V'inv, rfl⟩
        have eq : V' = V := Submodule.eq_of_le_of_finrank_le inf_le_left le
        have h0 : N x = 0 := (eq.ge hx).2
        rwa [hN, LinearMap.sub_apply, sub_eq_zero] at h0
      exact ⟨w, hw, eig w hwV⟩
    · push Not at single
      obtain ⟨m, hm⟩ := single
      obtain ⟨μ, hμ⟩ : ∃ μ : K, ¬End.maxGenEigenspace (T m) μ ≤ U := by
        by_contra! h
        exact hU (top_le_iff.1 ((End.iSup_maxGenEigenspace_eq_top (T m)).ge.trans (iSup_le h)))
      set F : Submodule K E := End.maxGenEigenspace (T m) μ with hF
      have Finv : ∀ n, ∀ y ∈ F, T n y ∈ F := fun n y hy ↦
        End.mapsTo_maxGenEigenspace_of_comm (hT m n) μ hy
      let T' : J → End K F := fun n ↦ (T n).restrict (Finv n)
      have T'comm : ∀ a b, Commute (T' a) (T' b) := fun a b ↦
        LinearMap.ext fun y ↦ Subtype.ext (LinearMap.congr_fun (hT a b).eq y)
      have U' : U.comap F.subtype ≠ ⊤ := fun h ↦ hμ fun y hy ↦
        (h.ge (mem_top : (⟨y, hy⟩ : F) ∈ ⊤))
      have small : finrank K F < d := hd ▸ Submodule.finrank_lt (hm μ)
      obtain ⟨χ, hχ, x, hx, hev⟩ := ih _ small F rfl T' T'comm _ U'
      obtain ⟨y, hy, hyU⟩ := SetLike.not_le_iff_exists.1 hχ
      refine ⟨χ, fun h ↦ hyU (h ((mem_iInf _).2 fun n ↦ ?_)), x, ?_, fun n ↦ ?_⟩
      · exact (End.genEigenspace_restrict (T n) F ⊤ (χ n) (Finv n)).le ((mem_iInf _).1 hy n)
      · exact fun h0 ↦ hx (Subtype.ext h0)
      · exact congrArg Subtype.val (hev n)

/-- Commuting operators on an invariant subspace have a joint generalised eigenspace outside any
proper subspace, and a common eigenvector with the same eigenvalues. -/
lemma New.exists_eigenvector_of_commute (hS : ∀ m : ι, ∀ x ∈ S, φ m x ∈ S)
    (h_comm : ∀ m n : ι, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x)) {U : Submodule k S} (hU_ne : U ≠ ⊤) :
    ∃ χ : ι → k,
      ¬(⨅ m : ι, End.maxGenEigenspace (restrict (φ m) (hS m)) (χ m) ≤ U) ∧
      ∃ x ∈ S, x ≠ 0 ∧ ∀ m : ι, φ m x = χ m • x := by
  obtain ⟨χ, h, x, hx, hev⟩ := New.exists_eigen_of_commute_finrank (finrank k S) S rfl
    (fun m ↦ restrict (φ m) (hS m))
    (fun a b ↦ LinearMap.ext fun x ↦ Subtype.ext (h_comm a b x x.2)) U hU_ne
  exact ⟨χ, h, x, x.2, fun h0 ↦ hx (Subtype.ext h0), fun m ↦ congrArg Subtype.val (hev m)⟩

/-- An eigen-functional not vanishing on `S` has its eigenvalues realised by a vector of `S`. -/
lemma New.exists_eigenvector_of_functional (hS : ∀ m : ι, ∀ x ∈ S, φ m x ∈ S)
    (h_comm : ∀ m n : ι, ∀ x ∈ S, φ m (φ n x) = φ n (φ m x)) {η : ι → k} (l : W →ₗ[k] k)
    (hl_ne : ¬S ≤ l.ker) (hl : ∀ (m : ι) (x : W), l (φ m x) = η m * l x) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ m : ι, φ m x = η m • x := by
  have ker_ne : l.ker.comap S.subtype ≠ ⊤ := fun h ↦ hl_ne fun y hy ↦
    (h.ge (mem_top : (⟨y, hy⟩ : S) ∈ ⊤))
  obtain ⟨χ, h, x, hxS, hx, hev⟩ := New.exists_eigenvector_of_commute φ hS h_comm ker_ne
  obtain ⟨y, hy, hly⟩ := SetLike.not_le_iff_exists.1 h
  have hly' : l y ≠ 0 := hly
  have eq : η = χ := by
    funext m
    obtain ⟨e, he⟩ := (End.mem_maxGenEigenspace _ _ _).1 ((mem_iInf _).1 hy m)
    set R : End k S := restrict (φ m) (hS m) - χ m • 1 with hR
    have value : ∀ (j : ℕ) (z : S), l ((R ^ j) z) = (η m - χ m) ^ j * l z := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro z
        have step : l (R z) = (η m - χ m) * l z := by
          have e1 : ((R z : S) : W) = φ m z - χ m • (z : W) := rfl
          rw [e1, map_sub, map_smul, hl, smul_eq_mul, sub_mul]
        rw [pow_succ, Module.End.mul_apply, ih, step, ← mul_assoc, ← pow_succ]
    have h0 := value e y
    rw [he, ZeroMemClass.coe_zero, map_zero] at h0
    exact sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 h0.symm).resolve_right hly')).1
  subst eq
  exact ⟨x, hxS, hx, hev⟩

/-- If the letters have no joint eigenvector with eigenvalues `η`, some combination of words kills
`Φ` but takes the value `1` at `η`. -/
lemma New.Variety.exists_words_comb_eq_zero [Module.Finite k W] {α : Type*}
    (Φ : List α → End k W) (mul_word : ∀ (s : α) (L : List α), Φ [s] * Φ L = Φ (L ++ [s]))
    (h_comm : ∀ s t : α, Commute (Φ [s]) (Φ [t])) {η : α → k}
    (no_eigen : ∀ x : W, (∀ s : α, Φ [s] x = η s • x) → x = 0) :
    ∃ f : List α →₀ k,
      f.sum (fun (L : List α) (a : k) ↦ a * (L.map η).prod) = 1 ∧
      f.sum (fun (L : List α) (a : k) ↦ a • Φ L) = 0 := by
  let w : List α → k × End k W := fun L ↦ ((L.map η).prod, Φ L)
  set S : Submodule k (k × End k W) := span k (Set.range w) with hS
  have target : ((1, 0) : k × End k W) ∈ S := by
    by_contra hout
    let φ : α → End k (k × End k W) := fun s ↦ mulLeft k (η s, Φ [s])
    have word : ∀ s L, φ s (w L) = w (L ++ [s]) := by
      intro s L
      refine Prod.ext ?_ (mul_word s L)
      change η s * (L.map η).prod = ((L ++ [s]).map η).prod
      rw [List.map_append, List.prod_append, mul_comm]
      simp
    have stable : ∀ s, ∀ y ∈ S, φ s y ∈ S := by
      intro s y hy
      have h : S ≤ S.comap (φ s) := span_le.2 (Set.forall_mem_range.2 fun L ↦ by
        change φ s (w L) ∈ S
        rw [word]
        exact subset_span ⟨_, rfl⟩)
      exact h hy
    have comm : ∀ s t, ∀ y ∈ S, φ s (φ t y) = φ t (φ s y) := by
      intro s t y _
      have c : Commute ((η s, Φ [s]) : k × End k W) (η t, Φ [t]) :=
        Prod.ext (mul_comm _ _) (h_comm s t).eq
      exact c.left_comm y
    have not_le : ¬S ≤ (LinearMap.fst k k (End k W)).ker := fun h ↦ by
      have h1 : (LinearMap.fst k k (End k W)) (w []) = 0 := h (subset_span ⟨[], rfl⟩)
      exact one_ne_zero h1
    obtain ⟨⟨z, x⟩, mem, ne, eig⟩ :=
      New.exists_eigenvector_of_functional φ stable comm _ not_le fun _ _ ↦ rfl
    have x0 : x = 0 := LinearMap.ext fun v ↦ no_eigen _ fun s ↦
      LinearMap.congr_fun (congrArg Prod.snd (eig s)) v
    have z0 : z ≠ 0 := fun h ↦ ne (by rw [h, x0]; rfl)
    have h := S.smul_mem z⁻¹ mem
    rw [Prod.smul_mk, x0, smul_zero, smul_eq_mul, inv_mul_cancel₀ z0] at h
    exact hout h
  obtain ⟨f, hf⟩ := mem_span_range_iff_exists_finsupp.1 target
  refine ⟨f, ?_, ?_⟩
  · have h := congrArg (LinearMap.fst k k (End k W)) hf
    rw [map_finsuppSum] at h
    exact h
  · have h := congrArg (LinearMap.snd k k (End k W)) hf
    rw [map_finsuppSum] at h
    exact h

lemma New.exists_eigencharacter_of_ne_bot {M : Type*} [CommMonoid M] (ρ : M →* End k W)
    (hS : ∀ m : M, ∀ x ∈ S, ρ m x ∈ S) (hS_ne : S ≠ ⊥) :
    ∃ χ : M →* k, ∃ x ∈ S, x ≠ 0 ∧ ∀ m : M, ρ m x = χ m • x := by
  have comm : ∀ m n : M, ∀ x ∈ S, ρ m (ρ n x) = ρ n (ρ m x) := by
    intro m n x _
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hS_ne
  obtain ⟨χ, -, x, hxS, hx, eig⟩ := New.exists_eigenvector_of_commute ρ hS comm bot_ne_top
  have inj : Function.Injective fun c : k ↦ c • x := smul_left_injective k hx
  have one : χ 1 = 1 := inj (by
    change χ 1 • x = (1 : k) • x
    rw [← eig, map_one, Module.End.one_apply, one_smul])
  have mul : ∀ m n : M, χ (m * n) = χ m * χ n := fun m n ↦ inj (by
    change χ (m * n) • x = (χ m * χ n) • x
    rw [← eig, map_mul, Module.End.mul_apply, eig n, map_smul, eig m, smul_smul, mul_comm])
  exact ⟨⟨⟨χ, one⟩, mul⟩, x, hxS, hx, eig⟩

lemma New.exists_eigencharacter {M : Type*} [CommMonoid M] (ρ : M →* End k W)
    (hS : ∀ m : M, ∀ x ∈ S, ρ m x ∈ S) (hS_ne : ¬S ≤ ⊥) :
    ∃ χ : M →* k, ∃ x ∈ S, x ≠ 0 ∧ ∀ m : M, ρ m x = χ m • x :=
  New.exists_eigencharacter_of_ne_bot ρ hS fun h ↦ hS_ne h.le

end CommonEigenvectors

/-! ## Eigensystems from a twisted trace identity -/

section EigensystemTransfer
open Module End LinearMap Submodule

namespace New

variable {V V' I I' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- On a generalised eigenspace the trace is `eigenvalue × dimension`. -/
lemma trace_restrict_ne_zero {p : Submodule ℂ V} [FiniteDimensional ℂ p] {b : End ℂ V} {c : ℂ}
    (hc : c ≠ 0) (hp_ne : p ≠ ⊥) (hp_le : p ≤ maxGenEigenspace b c)
    (h_stable : ∀ x ∈ p, b x ∈ p) :
    trace ℂ p (restrict b h_stable) ≠ 0 := by
  set N : End ℂ p := restrict b h_stable - c • 1 with hN
  have nil : IsNilpotent N := isNilpotent_iff_of_finite.2 fun v ↦
    mem_genEigenspace_top.1 ((genEigenspace_restrict b p ⊤ c h_stable).ge (hp_le v.2))
  have split : restrict b h_stable = c • 1 + N := by rw [hN, add_sub_cancel]
  have tr : trace ℂ p (restrict b h_stable) = c * finrank ℂ p := by
    rw [split, map_add, map_smul, trace_one, smul_eq_mul,
      (isNilpotent_trace_of_isNilpotent nil).eq_zero, add_zero]
  have : Nontrivial p := Submodule.nontrivial_iff_ne_bot.2 hp_ne
  rw [tr]
  exact mul_ne_zero hc (by exact_mod_cast (finrank_pos (R := ℂ) (M := p)).ne')

lemma eq_zero_of_pow_apply_eq_zero_of_mem_maxGenEigenspace {f : End ℂ V} {μ ν : ℂ} (hne : μ ≠ ν)
    {N : ℕ} {v : V} (hμ : ((f - μ • 1) ^ N) v = 0) (hν : v ∈ maxGenEigenspace f ν) : v = 0 :=
  disjoint_def.1 (disjoint_genEigenspace f hne ⊤ ⊤) v ((mem_maxGenEigenspace f μ v).2 ⟨N, hμ⟩) hν

lemma trace_mul_mul_eq_of_mul_eq_mul {f g s u : End ℂ V} (hs : s * f = g * s) (hu : Commute u g) :
    trace ℂ V (f * (u * s)) = trace ℂ V (g * (u * s)) := by
  rw [trace_mul_comm, mul_assoc, hs, ← mul_assoc, hu.eq, mul_assoc]

/-- A non-zero linear form on an invariant space of the regular representation is non-zero on some
joint generalised eigenvector. -/
lemma exists_pow_sub_smul_mul_eq_zero_of_commute {R : Type*} {κ : Sort*} [Ring R] [Algebra ℂ R]
    {S : Submodule ℂ R} [FiniteDimensional ℂ S] {G : κ → R}
    (hG_comm : ∀ a a' : κ, Commute (G a) (G a')) (hG_maps : ∀ a : κ, ∀ z ∈ S, G a * z ∈ S)
    {τ : S →ₗ[ℂ] ℂ} (hτ : τ.ker ≠ ⊤) :
    ∃ (χ : κ → ℂ) (z : S), τ z ≠ 0 ∧ ∀ a : κ, ∃ N : ℕ, (G a - χ a • 1) ^ N * (z : R) = 0 := by
  let L : κ → End ℂ R := fun a ↦ Algebra.lmul ℂ R (G a)
  have comm : ∀ a a' : κ, ∀ z ∈ S, L a (L a' z) = L a' (L a z) :=
    fun a a' z _ ↦ (hG_comm a a').left_comm z
  obtain ⟨χ, h, -⟩ := New.exists_eigenvector_of_commute L hG_maps comm hτ
  obtain ⟨z, hz, hτz⟩ := SetLike.not_le_iff_exists.1 h
  refine ⟨χ, z, hτz, fun a ↦ ?_⟩
  have mem : (z : R) ∈ maxGenEigenspace (L a) (χ a) :=
    (genEigenspace_restrict (L a) S ⊤ (χ a) (hG_maps a)).le ((mem_iInf _).1 hz a)
  obtain ⟨N, hN⟩ := (mem_maxGenEigenspace (L a) (χ a) z).1 mem
  refine ⟨N, ?_⟩
  have e : L a - χ a • 1 = Algebra.lmul ℂ R (G a - χ a • 1) := by
    rw [map_sub, map_smul, map_one]
  rwa [e, ← map_pow] at hN

lemma exists_eigenvector_mem_range_of_commute [FiniteDimensional ℂ V'] {A' : I' → End ℂ V'}
    (hA' : ∀ a b : I', Commute (A' a) (A' b)) {f : End ℂ V'} (hf : ∀ a : I', Commute f (A' a))
    (hf_ne : f ≠ 0) :
    ∃ (Θ : I' → ℂ) (v : V'), f v ≠ 0 ∧ ∀ a : I', A' a (f v) = Θ a • f v := by
  have : Nontrivial f.range := Submodule.nontrivial_iff_ne_bot.2 (mt range_eq_bot.1 hf_ne)
  have stable : ∀ a : I', ∀ u ∈ f.range, A' a u ∈ f.range := by
    rintro a _ ⟨v, rfl⟩
    exact ⟨A' a v, LinearMap.congr_fun (hf a).eq v⟩
  obtain ⟨Θ, -, x, ⟨v, rfl⟩, hv, hΘ⟩ := New.exists_eigenvector_of_commute A' stable
    (fun a b u _ ↦ LinearMap.congr_fun (hA' a b).eq u) (U := ⊥) bot_ne_top
  exact ⟨Θ, v, hv, hΘ⟩

lemma apply_mem_iInf_maxGenEigenspace_of_commute {f : I → End ℂ V} {g : End ℂ V}
    (hg : ∀ a : I, Commute g (f a)) (θ : I → ℂ) (v : V)
    (hv : v ∈ ⨅ a : I, maxGenEigenspace (f a) (θ a)) :
    g v ∈ ⨅ a : I, maxGenEigenspace (f a) (θ a) := by
  refine (mem_iInf _).2 fun a ↦ ?_
  obtain ⟨N, hN⟩ := (mem_maxGenEigenspace _ _ _).1 ((mem_iInf _).1 hv a)
  have c : Commute g ((f a - θ a • 1) ^ N) :=
    ((hg a).sub_right ((Commute.one_right g).smul_right _)).pow_right N
  refine (mem_maxGenEigenspace _ _ _).2 ⟨N, ?_⟩
  have h := LinearMap.congr_fun c.eq v
  rw [Module.End.mul_apply, Module.End.mul_apply, hN, map_zero] at h
  exact h.symm

lemma apply_mem_inf_iInf_maxGenEigenspace_of_commute_restrict {p : Submodule ℂ V}
    {f : I → End ℂ V} {g : End ℂ V} (hf_maps : ∀ a : I, ∀ v ∈ p, f a v ∈ p)
    (hg_maps : ∀ v ∈ p, g v ∈ p)
    (h_comm : ∀ a : I, Commute (g.restrict hg_maps) ((f a).restrict (hf_maps a))) (θ : I → ℂ)
    (v : V) (hv : v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) :
    g v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a) := by
  rw [inf_iInf_maxGenEigenspace_of_forall_mapsTo f p hf_maps] at hv ⊢
  obtain ⟨u, hu, rfl⟩ := hv
  exact ⟨g.restrict hg_maps u, apply_mem_iInf_maxGenEigenspace_of_commute h_comm θ u hu, rfl⟩

lemma trace_restrict_iInf_maxGenEigenspace_ne_zero {p : Submodule ℂ V} {f : I → End ℂ V}
    {g : End ℂ V} (hf_maps : ∀ a : I, ∀ v ∈ p, f a v ∈ p) (hg_maps : ∀ v ∈ p, g v ∈ p) (θ : I → ℂ)
    (h_stable : ∀ v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a),
      g v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a))
    (h_trace_ne :
      trace ℂ ↥(p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) (g.restrict h_stable) ≠ 0)
    (h_stable_restrict : ∀ v ∈ ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a),
      g.restrict hg_maps v ∈ ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a)) :
    trace ℂ ↥(⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a))
      ((g.restrict hg_maps).restrict h_stable_restrict) ≠ 0 := by
  set U : Submodule ℂ p := ⨅ a : I, maxGenEigenspace ((f a).restrict (hf_maps a)) (θ a) with hU
  have image : p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a) = U.map p.subtype :=
    inf_iInf_maxGenEigenspace_of_forall_mapsTo f p hf_maps
  let e : ↥(p ⊓ ⨅ a : I, maxGenEigenspace (f a) (θ a)) ≃ₗ[ℂ] U :=
    (LinearEquiv.ofEq _ _ image).trans (p.equivSubtypeMap U).symm
  have conj : e.conj (g.restrict h_stable) = (g.restrict hg_maps).restrict h_stable_restrict := rfl
  rw [← conj, trace_conj']
  exact h_trace_ne

lemma exists_eigenvector_and_forall_eigenvalue_eq [FiniteDimensional ℂ V'] {κ : Sort*}
    {A' : I' → End ℂ V'} (hA' : ∀ a a' : I', Commute (A' a) (A' a')) {f : End ℂ V'}
    (hf : ∀ a : I', Commute f (A' a)) (hf_ne : f ≠ 0) {G : κ → End ℂ V'} {χ : κ → ℂ}
    (h_range : ∀ (a : κ) (v : V'), f v ∈ maxGenEigenspace (G a) (χ a)) :
    ∃ (Θ : I' → ℂ) (v : V'), f v ≠ 0 ∧ (∀ a : I', A' a (f v) = Θ a • f v) ∧
      ∀ (a : κ) (z : ℂ), G a (f v) = z • f v → χ a = z := by
  obtain ⟨Θ, v, hv, hΘ⟩ := exists_eigenvector_mem_range_of_commute hA' hf hf_ne
  refine ⟨Θ, v, hv, hΘ, fun a z hz ↦ by_contra fun h_ne ↦ ?_⟩
  exact hv (disjoint_def.1 (disjoint_genEigenspace (G a) h_ne ⊤ ⊤) _ (h_range a v)
    (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 hz)))

/-- Transfer of an eigensystem through `tr (y s) = c tr x`. The identity is carried by the whole
commutative algebra `R ⊂ End V × End V'` generated by the matched pairs `(A (k a), A' (j a))` and by
`(0, A' a - A' a')` for `s`-conjugate `a, a'`; a joint generalised eigenvector of `R` with
`tr (x A_b | U) ≠ 0` gives the eigensystem. -/
lemma exists_eigenvector_of_trace_mul_eq [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
    {J : Sort*} {A : J → End ℂ V} {A' : I' → End ℂ V'} (hA : ∀ a a' : J, Commute (A a) (A a'))
    (hA' : ∀ a a' : I', Commute (A' a) (A' a')) (k : I → J) (j : I → I') (b : J) (i : I')
    (θ : I → ℂ)
    (h_stable : ∀ v ∈ ⨅ a : I, maxGenEigenspace (A (k a)) (θ a),
      A b v ∈ ⨅ a : I, maxGenEigenspace (A (k a)) (θ a))
    (h_trace_ne :
      trace ℂ ↥(⨅ a : I, maxGenEigenspace (A (k a)) (θ a)) ((A b).restrict h_stable) ≠ 0)
    {s : End ℂ V'} {c : ℂ} (hc : c ≠ 0) {Q : Set (End ℂ V × End ℂ V')} (hQ_mem : (A b, A' i) ∈ Q)
    (hQ_trace : ∀ t ∈ Q, trace ℂ V' (t.2 * s) = c * trace ℂ V t.1)
    (hQ_stable : ∀ t ∈ Q, ∀ a : I, (A (k a), A' (j a)) * t ∈ Q) :
    ∃ (Θ : I' → ℂ) (v w : V'), (∀ a a' : I', s * A' a = A' a' * s → Θ a = Θ a') ∧
      Θ ∘ j = θ ∧
      v = A' i w ∧ v ≠ 0 ∧ ∀ a : I', A' a v = Θ a • v := by
  classical
  set U : Submodule ℂ V := ⨅ a : I, maxGenEigenspace (A (k a)) (θ a) with hU
  let κ : Type _ := I ⊕ {e : I' × I' // s * A' e.1 = A' e.2 * s}
  let G : κ → End ℂ V × End ℂ V' :=
    Sum.elim (fun a ↦ (A (k a), A' (j a))) fun e ↦ (0, A' e.1.1 - A' e.1.2)
  set R : Submodule ℂ (End ℂ V × End ℂ V') :=
    Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range G)) with hR
  have G_fst : ∀ (g : κ) (a : J), Commute (G g).1 (A a) := by
    rintro (g | g) a
    exacts [hA _ _, Commute.zero_left _]
  have G_snd : ∀ (g : κ) (a : I'), Commute (G g).2 (A' a) := by
    rintro (g | g) a
    exacts [hA' _ _, (hA' _ _).sub_left (hA' _ _)]
  have G_comm : ∀ g g' : κ, Commute (G g) (G g') := by
    intro g g'
    refine Prod.ext ?_ ?_
    · change (G g).1 * (G g').1 = (G g').1 * (G g).1
      rcases g' with g' | g'
      · exact (G_fst g (k g')).eq
      · change (G g).1 * 0 = 0 * (G g).1
        rw [mul_zero, zero_mul]
    · change (G g).2 * (G g').2 = (G g').2 * (G g).2
      rcases g' with g' | g'
      · exact (G_snd g (j g')).eq
      · exact ((G_snd g g'.1.1).sub_right (G_snd g g'.1.2)).eq
  have G_maps : ∀ g : κ, ∀ z ∈ R, G g * z ∈ R := fun g z hz ↦
    Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨g, rfl⟩) hz
  have R_comm : ∀ r ∈ R, (∀ a : J, Commute r.1 (A a)) ∧ ∀ a : I', Commute r.2 (A' a) := by
    intro r hr
    change r ∈ Algebra.adjoin ℂ (Set.range G) at hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact ⟨G_fst g, G_snd g⟩
    | algebraMap z =>
      exact ⟨fun a ↦ Algebra.commute_algebraMap_left z _,
        fun a ↦ Algebra.commute_algebraMap_left z _⟩
    | add x y _ _ hx hy =>
      exact ⟨fun a ↦ (hx.1 a).add_left (hy.1 a), fun a ↦ (hx.2 a).add_left (hy.2 a)⟩
    | mul x y _ _ hx hy =>
      exact ⟨fun a ↦ (hx.1 a).mul_left (hy.1 a), fun a ↦ (hx.2 a).mul_left (hy.2 a)⟩
  have mono : ∀ w ∈ Submonoid.closure (Set.range G), w * (A b, A' i) ∈ Q ∨
      (w.1 = 0 ∧ ∃ (e : {e : I' × I' // s * A' e.1 = A' e.2 * s}) (m : End ℂ V'),
        w.2 = (A' e.1.1 - A' e.1.2) * m ∧ ∀ a, Commute m (A' a)) := by
    intro w hw
    induction hw using Submonoid.closure_induction_left with
    | one => exact Or.inl (by rwa [one_mul])
    | mul_left x hx y hy ih =>
      obtain ⟨g, rfl⟩ := hx
      have hyR : y ∈ R := (Submonoid.closure_le.2
        (Algebra.subset_adjoin : Set.range G ⊆ Algebra.adjoin ℂ (Set.range G)) :
          Submonoid.closure (Set.range G)
            ≤ (Algebra.adjoin ℂ (Set.range G)).toSubsemiring.toSubmonoid) hy
      rcases g with g | e
      · rcases ih with h | ⟨h1, e, m, h2, hm⟩
        · refine Or.inl ?_
          rw [mul_assoc]
          exact hQ_stable _ h g
        · refine Or.inr ⟨?_, e, A' (j g) * m, ?_, fun a ↦ (hA' _ _).mul_left (hm a)⟩
          · change A (k g) * y.1 = 0
            rw [h1, mul_zero]
          · change A' (j g) * y.2 = _
            rw [h2, ← mul_assoc, ((hA' (j g) e.1.1).sub_right (hA' (j g) e.1.2)).eq, mul_assoc]
      · refine Or.inr ⟨?_, e, y.2, rfl, (R_comm y hyR).2⟩
        change 0 * y.1 = 0
        exact zero_mul _
  have identity : ∀ r ∈ R, trace ℂ V' (r.2 * A' i * s) = c * trace ℂ V (r.1 * A b) := by
    intro r hr
    change r ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range G)) at hr
    rw [Algebra.adjoin_eq_span] at hr
    induction hr using Submodule.span_induction with
    | mem w hw =>
      rcases mono w hw with h | ⟨h1, e, m, h2, hm⟩
      · exact hQ_trace _ h
      · have h3 := trace_mul_mul_eq_of_mul_eq_mul e.2 (u := m * A' i)
          ((hm e.1.2).mul_left (hA' i e.1.2))
        rw [h1, h2, zero_mul, map_zero, mul_zero]
        simp only [sub_mul, map_sub, mul_assoc] at h3 ⊢
        exact sub_eq_zero.2 h3
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add, hx, hy, mul_add]
    | smul z x _ hx =>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, map_smul, hx, smul_eq_mul]
      ring
  have hUx : ∀ r : R, ∀ v ∈ U, (r.1.1 * A b) v ∈ U := fun r v hv ↦
    apply_mem_iInf_maxGenEigenspace_of_commute
      (fun a ↦ ((R_comm r.1 r.2).1 (k a)).mul_left (hA b (k a))) θ v hv
  let ρ : R →ₗ[ℂ] End ℂ U :=
    { toFun := fun r ↦ (r.1.1 * A b).restrict (hUx r)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let τ : R →ₗ[ℂ] ℂ := trace ℂ U ∘ₗ ρ
  have one_mem : (1 : End ℂ V × End ℂ V') ∈ R := Subalgebra.one_mem _
  have h_one : τ ⟨1, one_mem⟩ = trace ℂ U ((A b).restrict h_stable) := rfl
  have hτ : τ.ker ≠ ⊤ := fun h ↦
    h_trace_ne (h_one.symm.trans (LinearMap.congr_fun (ker_eq_top.1 h) ⟨1, one_mem⟩))
  obtain ⟨χ, z, hτz, nil⟩ := exists_pow_sub_smul_mul_eq_zero_of_commute G_comm G_maps hτ
  set x : End ℂ V := z.1.1 with hx
  set y : End ℂ V' := z.1.2 with hy
  obtain ⟨x_comm, y_comm⟩ := R_comm z.1 z.2
  choose N hN using nil
  have hN_fst : ∀ (g : κ) (v : V), (((G g).1 - χ g • 1) ^ N g) (x v) = 0 := fun g v ↦
    LinearMap.congr_fun (congrArg Prod.fst (hN g)) v
  have hN_snd : ∀ (g : κ) (v : V'), (((G g).2 - χ g • 1) ^ N g) (y v) = 0 := fun g v ↦
    LinearMap.congr_fun (congrArg Prod.snd (hN g)) v
  have eig : ∀ (v : U) (g : κ), (x * A b) v ∈ maxGenEigenspace (G g).1 (Sum.elim θ 0 g) := by
    intro v g
    rcases g with g | e
    · exact (mem_iInf _).1 (hUx z v v.2) g
    · refine eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.2 ?_)
      change (0 : End ℂ V) _ = (0 : ℂ) • _
      rw [zero_smul, LinearMap.zero_apply]
  have hχ : χ = Sum.elim θ 0 := by
    funext g
    by_contra h_ne
    have zero : ∀ v : U, (x * A b) v = 0 := fun v ↦
      eq_zero_of_pow_apply_eq_zero_of_mem_maxGenEigenspace h_ne (hN_fst g (A b v)) (eig v g)
    have ρ0 : ρ z = 0 := LinearMap.ext fun v ↦ Subtype.ext (zero v)
    exact hτz (by simp [τ, ρ0])
  subst hχ
  have h_ne : y * A' i ≠ 0 := by
    intro zero
    have h := identity z.1 z.2
    rw [← hx, ← hy, zero, zero_mul, map_zero] at h
    have h0 : trace ℂ V (x * A b) = 0 := (mul_eq_zero.1 h.symm).resolve_left hc
    have range : ∀ v : V, (x * A b) v ∈ U := fun v ↦
      (mem_iInf _).2 fun a ↦
        (mem_maxGenEigenspace (A (k a)) (θ a) _).2 ⟨N (.inl a), hN_fst (.inl a) (A b v)⟩
    exact hτz ((trace_restrict_eq_of_forall_mem U (x * A b) range).trans h0)
  obtain ⟨Θ, v, hv, hΘ, eigval⟩ :=
    exists_eigenvector_and_forall_eigenvalue_eq (G := fun g ↦ (G g).2) (χ := Sum.elim θ 0) hA'
      (f := y * A' i) (fun a ↦ (y_comm a).mul_left (hA' i a)) h_ne
      fun g v ↦ (mem_maxGenEigenspace _ _ _).2 ⟨N g, hN_snd g (A' i v)⟩
  have invariant : ∀ a a' : I', s * A' a = A' a' * s → Θ a = Θ a' := by
    intro a a' h
    have sub : (A' a - A' a') ((y * A' i) v) = (Θ a - Θ a') • (y * A' i) v := by
      rw [LinearMap.sub_apply, hΘ, hΘ, sub_smul]
    exact sub_eq_zero.1 (eigval (.inr ⟨(a, a'), h⟩) _ sub).symm
  have extends_ : Θ ∘ j = θ := funext fun a ↦ (eigval (.inl a) (Θ (j a)) (hΘ (j a))).symm
  exact ⟨Θ, (y * A' i) v, y v, invariant, extends_, LinearMap.congr_fun (y_comm i).eq v, hv, hΘ⟩

/-- The same for operators preserving a finite-dimensional subspace `p` and commuting on it. -/
lemma exists_eigenvector_of_trace_identity {p : Submodule ℂ V} [FiniteDimensional ℂ p]
    [FiniteDimensional ℂ V'] {J : Sort*} {B : J → End ℂ V} {A' : I' → End ℂ V'}
    (hB_maps : ∀ a : J, ∀ v ∈ p, B a v ∈ p)
    (hB_comm : ∀ a a' : J, Commute ((B a).restrict (hB_maps a)) ((B a').restrict (hB_maps a')))
    (hA' : ∀ a a' : I', Commute (A' a) (A' a')) (k : I → J) (j : I → I') (b : J) (i : I')
    (θ : I → ℂ)
    (h_stable : ∀ v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (B (k a)) (θ a),
      B b v ∈ p ⊓ ⨅ a : I, maxGenEigenspace (B (k a)) (θ a))
    (h_trace_ne :
      trace ℂ ↥(p ⊓ ⨅ a : I, maxGenEigenspace (B (k a)) (θ a)) ((B b).restrict h_stable) ≠ 0)
    {s : End ℂ V'} {c : ℂ} (hc : c ≠ 0) {Q : Set (End ℂ p × End ℂ V')}
    (hQ_mem : ((B b).restrict (hB_maps b), A' i) ∈ Q)
    (hQ_trace : ∀ t ∈ Q, trace ℂ V' (t.2 * s) = c * trace ℂ p t.1)
    (hQ_stable : ∀ t ∈ Q, ∀ a : I, ((B (k a)).restrict (hB_maps (k a)), A' (j a)) * t ∈ Q) :
    ∃ (Θ : I' → ℂ) (v w : V'), (∀ a a' : I', s * A' a = A' a' * s → Θ a = Θ a') ∧
      Θ ∘ j = θ ∧
      v = A' i w ∧ v ≠ 0 ∧ ∀ a : I', A' a v = Θ a • v := by
  let A : J → End ℂ p := fun a ↦ (B a).restrict (hB_maps a)
  have hU : ∀ v ∈ ⨅ a : I, maxGenEigenspace (A (k a)) (θ a),
      A b v ∈ ⨅ a : I, maxGenEigenspace (A (k a)) (θ a) :=
    apply_mem_iInf_maxGenEigenspace_of_commute (fun a ↦ hB_comm b (k a)) θ
  exact exists_eigenvector_of_trace_mul_eq (A := A) hB_comm hA' k j b i θ hU
    (trace_restrict_iInf_maxGenEigenspace_ne_zero (fun a ↦ hB_maps (k a)) (hB_maps b) θ h_stable
      h_trace_ne hU) hc hQ_mem hQ_trace hQ_stable

end New

end EigensystemTransfer

/-! ## Amitsur's theorem on integral characteristic polynomials -/

namespace New

variable {B A n Λ : Type*} [CommRing B] [CommRing A] [Fintype n] [DecidableEq n] [Algebra B A]
  [Ring Λ] [Algebra B Λ] (ρ : Λ →ₐ[B] Matrix n n A)

open Polynomial Matrix Pointwise

/-- Cayley–Hamilton: if the characteristic polynomials have coefficients in `B`, the adjugate of
`ρ w` comes from `Λ`. -/
lemma exists_adjugate_of_charpoly_mem
    (h_coeff : ∀ (w : Λ) (k : ℕ), (ρ w).charpoly.coeff k ∈ (algebraMap B A).range) (w : Λ) :
    ∃ (v : Λ) (F : B), (ρ w).det = algebraMap B A F ∧ ρ v * ρ w = F • 1 ∧ ρ w * ρ v = F • 1 := by
  obtain ⟨Q, hQ⟩ : ∃ Q : B[X], Q.map (algebraMap B A) = (ρ w).charpoly :=
    (lifts_iff_coeff_lifts _).2 (h_coeff w)
  let u : B := (-1) ^ Fintype.card n
  set v : Λ := (-u) • aeval w Q.divX with hv
  have det_eq : (ρ w).det = algebraMap B A (u * Q.coeff 0) := by
    rw [det_eq_sign_charpoly_coeff, ← hQ, coeff_map, map_mul, map_pow, map_neg, map_one]
  have ch : aeval w Q.divX * w = w * aeval w Q.divX := by
    have h := congrArg (aeval w) (X_mul (p := Q.divX))
    rw [map_mul, map_mul, aeval_X] at h
    exact h.symm
  have vanish : aeval (ρ w) Q = 0 := by
    rw [← aeval_map_algebraMap A, hQ, aeval_self_charpoly]
  have key : ρ (aeval w Q.divX) * ρ w = -(algebraMap B (Matrix n n A) (Q.coeff 0)) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← vanish]
    conv_rhs => rw [← Q.divX_mul_X_add]
    rw [map_add, map_mul, aeval_X, aeval_C, aeval_algHom_apply]
  have left : ρ v * ρ w = (u * Q.coeff 0) • 1 := by
    rw [hv, map_smul, smul_mul_assoc, key, Algebra.algebraMap_eq_smul_one, neg_smul, smul_neg,
      neg_neg, smul_smul]
  have comm : ρ w * ρ v = ρ v * ρ w := by
    rw [← map_mul, ← map_mul, hv, mul_smul_comm, smul_mul_assoc, ch]
  exact ⟨v, u * Q.coeff 0, det_eq, left, comm.trans left⟩

/-- `det (1 - u M)` for a central `u` is the reversed characteristic polynomial at `u`. -/
lemma det_one_sub_smul_map_C (M : Matrix n n A) (u : A[X]) :
    (1 - u • M.map C).det = M.charpolyRev.eval₂ C u := by
  have e : (eval₂RingHom (C : A →+* A[X]) u).mapMatrix (1 - (X : A[X]) • M.map C)
      = 1 - u • M.map C := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply] <;> ring
  rw [← e, ← RingHom.map_det]
  rfl

/-- Amitsur's theorem. Modulo `tᵉ`, `det (1 - t ρ(β))` stays in `B[t]` when `tʲ γ` is added to `β`,
by descending induction on `j`: split off the factor `1 - t ρ(tʲ b s)` for one spanning element. -/
lemma amitsur_charpoly_mem_of_span
    (hρ : Submodule.span B {s : Λ | ∀ k : ℕ, (ρ s).charpoly.coeff k ∈ (algebraMap B A).range} = ⊤)
    (w : Λ) (k : ℕ) : (ρ w).charpoly.coeff k ∈ (algebraMap B A).range := by
  set S : Set Λ := {s | ∀ k : ℕ, (ρ s).charpoly.coeff k ∈ (algebraMap B A).range} with hS
  set d : ℕ := revAt (Fintype.card n) k with hd
  set e : ℕ := d + 1 with he
  let π := Ideal.Quotient.mk (Ideal.span {(X ^ e : A[X])})
  set T : Subring A[X] := (π.comp (mapRingHom (algebraMap B A))).range.comap π with hT
  let f : Λ →+* Matrix n n A[X] := (C : A →+* A[X]).mapMatrix.comp (ρ : Λ →+* Matrix n n A)
  have central : ∀ a : Λ, Commute (f a) (scalar n (X : A[X])) := fun a ↦
    (scalar_commute (X : A[X]) (Commute.all _) (f a)).symm
  let Φ : Λ[X] →+* Matrix n n A[X] := eval₂RingHom' f (scalar n (X : A[X])) central
  have ΦC : ∀ a : Λ, Φ (C a) = (ρ a).map C := fun a ↦ eval₂_C _ _
  have ΦX : Φ X = scalar n (X : A[X]) := eval₂_X _ _
  have smul_X : ∀ M : Matrix n n A[X], scalar n (X : A[X]) * M = (X : A[X]) • M := fun M ↦ by
    rw [scalar_apply, ← smul_eq_diagonal_mul]
  have ΦXpow : ∀ (m : ℕ) (γ : Λ[X]), Φ (X ^ m * γ) = (X : A[X]) ^ m • Φ γ := by
    intro m γ
    rw [map_mul, map_pow, ΦX, ← map_pow, scalar_apply, ← smul_eq_diagonal_mul]
  let δ : Λ[X] → A[X] := fun β ↦ (1 - (X : A[X]) • Φ β).det
  let Good : Λ[X] → Prop := fun β ↦ δ β ∈ T
  have δ_mul : ∀ β μ : Λ[X], δ β * δ μ = δ (β + μ - β * (X * μ)) := by
    intro β μ
    simp only [δ]
    rw [← det_mul]
    congr 1
    have h : (X : A[X]) • Φ (β * (X * μ))
        = ((X : A[X]) • Φ β) * ((X : A[X]) • Φ μ) := by
      rw [map_mul, map_mul, ΦX, smul_X, smul_mul_assoc]
    rw [map_sub, map_add, smul_sub, smul_add, h, sub_mul, one_mul, mul_sub, mul_one]
    abel
  have factor_good : ∀ (s : Λ), s ∈ S → ∀ (b : B) (m : ℕ),
      δ (X ^ m * C (b • s)) ∈ T := by
    intro s hs b m
    have rev_mem : (ρ s).charpolyRev ∈ lifts (algebraMap B A) := by
      refine (lifts_iff_coeff_lifts _).2 fun i ↦ ?_
      rw [← reverse_charpoly, coeff_reverse]
      exact hs _
    obtain ⟨q, hq⟩ := (mem_lifts _).1 rev_mem
    have image : δ (X ^ m * C (b • s))
        = mapRingHom (algebraMap B A) (q.comp (X ^ (m + 1) * C b)) := by
      have map_b : (ρ (b • s)).map C = (C (algebraMap B A b) : A[X]) • (ρ s).map C := by
        rw [map_smul]
        ext i j : 1
        rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, map_apply, Algebra.smul_def, C_mul, smul_eq_mul]
      have h : (X : A[X]) • Φ (X ^ m * C (b • s))
          = (X ^ (m + 1) * C (algebraMap B A b)) • (ρ s).map C := by
        rw [ΦXpow, ΦC, map_b, smul_smul, smul_smul, ← pow_succ']
      simp only [δ]
      rw [h, det_one_sub_smul_map_C, ← hq, coe_mapRingHom, Polynomial.map_comp,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      rfl
    rw [image, hT, Subring.mem_comap]
    exact ⟨_, rfl⟩
  have step : ∀ (N j : ℕ), e - j = N → ∀ γ β : Λ[X], Good β → Good (β + X ^ j * γ) := by
    intro N
    induction N with
    | zero =>
      intro j hj γ β hβ
      have hej : e ≤ j := Nat.sub_eq_zero_iff_le.1 hj
      have π0 : π ((X : A[X]) ^ (j + 1)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega)))
      have same : π (δ (β + X ^ j * γ)) = π (δ β) := by
        simp only [δ]
        rw [RingHom.map_det, RingHom.map_det]
        congr 1
        rw [map_add Φ, ΦXpow, smul_add, smul_smul, ← pow_succ']
        ext a c
        simp only [RingHom.mapMatrix_apply, map_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, map_sub, map_add, map_mul, π0, zero_mul, add_zero]
      show δ (β + X ^ j * γ) ∈ T
      have hβ' : δ β ∈ T := hβ
      rw [hT, Subring.mem_comap] at hβ' ⊢
      rw [same]
      exact hβ'
    | succ N ih =>
      intro j hj γ
      have IH := ih (j + 1) (by omega)
      have mono : ∀ (b : B) (m : ℕ) (s : Λ), s ∈ S → ∀ β,
          Good β → Good (β + X ^ j * (X ^ m * C (b • s))) := by
        intro b m s hs β hβ
        set μ : Λ[X] := X ^ (j + m) * C (b • s) with hμ
        have assoc : X ^ j * (X ^ m * C (b • s)) = μ := by rw [hμ, pow_add, mul_assoc]
        have shift : β * (X * μ) = X ^ (j + 1) * (β * (X ^ m * C (b • s))) := by
          rw [← assoc, ← mul_assoc X, ← pow_succ', ← mul_assoc β, ← (commute_X_pow β (j + 1)).eq,
            mul_assoc]
        have good' : Good (β + μ - β * (X * μ)) := by
          change δ _ ∈ T
          rw [← δ_mul]
          exact mul_mem hβ (factor_good s hs b _)
        have h := IH (β * (X ^ m * C (b • s))) _ good'
        rw [← shift, sub_add_cancel] at h
        rwa [assoc]
      have all : γ ∈ AddSubmonoid.closure
          {g : Λ[X] | ∃ (b : B) (m : ℕ) (s : Λ), s ∈ S ∧ g = X ^ m * C (b • s)} := by
        have coeffs : ∀ (a : Λ) (m : ℕ), X ^ m * C a ∈ AddSubmonoid.closure
            {g : Λ[X] | ∃ (b : B) (m : ℕ) (s : Λ), s ∈ S ∧ g = X ^ m * C (b • s)} := by
          intro a m
          have ha : a ∈ AddSubmonoid.closure ((Set.univ : Set B) • S) := by
            have h : a ∈ (Submodule.span B S).toAddSubmonoid := by
              rw [hρ]
              trivial
            rwa [Submodule.span_eq_closure] at h
          induction ha using AddSubmonoid.closure_induction with
          | mem x hx =>
            obtain ⟨b, -, s, hs, rfl⟩ := Set.mem_smul.1 hx
            exact AddSubmonoid.subset_closure ⟨b, m, s, hs, rfl⟩
          | zero => simp
          | add x y _ _ hx hy =>
            rw [map_add, mul_add]
            exact add_mem hx hy
        induction γ using Polynomial.induction_on' with
        | add p q hp hq => exact add_mem hp hq
        | monomial m a =>
          rw [← C_mul_X_pow_eq_monomial, ← (commute_X_pow (C a) m).eq]
          exact coeffs a m
      induction all using AddSubmonoid.closure_induction with
      | mem g hg =>
        obtain ⟨b, m, s, hs, rfl⟩ := hg
        exact mono b m s hs
      | zero =>
        intro β hβ
        rwa [mul_zero, add_zero]
      | add x y _ _ hx hy =>
        intro β hβ
        rw [mul_add, ← add_assoc]
        exact hy _ (hx β hβ)
  have good0 : Good 0 := by
    change (1 - (X : A[X]) • Φ 0).det ∈ T
    rw [map_zero, smul_zero, sub_zero, det_one]
    exact one_mem T
  have good_w : Good (C w) := by
    have h := step e 0 (by omega) (C w) 0 good0
    rwa [pow_zero, one_mul, zero_add] at h
  have value : δ (C w) = (ρ w).charpolyRev := by
    simp only [δ]
    rw [ΦC]
    rfl
  obtain ⟨q, hq⟩ : ∃ q : B[X], π (mapRingHom (algebraMap B A) q) = π (ρ w).charpolyRev := by
    have h : π (δ (C w)) ∈ (π.comp (mapRingHom (algebraMap B A))).range := good_w
    rwa [value] at h
  have agree : algebraMap B A (q.coeff d) = (ρ w).charpolyRev.coeff d := by
    have h := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hq)
    have h0 := X_pow_dvd_iff.1 h d (by omega)
    rwa [coeff_sub, coe_mapRingHom, coeff_map, sub_eq_zero] at h0
  refine ⟨q.coeff d, agree.trans ?_⟩
  nontriviality A
  rw [← reverse_charpoly, coeff_reverse, charpoly_natDegree_eq_dim, hd, revAt_invol]

/-- Scaling a matrix by `a` scales the reversed characteristic polynomial's variable. -/
lemma charpoly_smul_coeff (a : A) (M : Matrix n n A) (k : ℕ) :
    (a • M).charpoly.coeff k = a ^ (Fintype.card n - k) * M.charpoly.coeff k := by
  nontriviality A
  by_cases h : Fintype.card n < k
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [charpoly_natDegree_eq_dim]),
      coeff_eq_zero_of_natDegree_lt (p := M.charpoly) (by rwa [charpoly_natDegree_eq_dim]),
      mul_zero]
  push Not at h
  have rev : (a • M).charpolyRev = M.charpolyRev.comp (C a * X) := by
    have e : (1 : Matrix n n A[X]) - (X : A[X]) • (a • M).map C = 1 - (C a * X) • M.map C := by
      congr 1
      ext i j : 1
      simp only [Matrix.smul_apply, map_apply, smul_eq_mul, C_mul]
      ring
    change (1 - (X : A[X]) • (a • M).map C).det = _
    rw [e, det_one_sub_smul_map_C]
    rfl
  have coeffs : ∀ N : Matrix n n A, N.charpolyRev.coeff (Fintype.card n - k) = N.charpoly.coeff k := by
    intro N
    rw [← reverse_charpoly, coeff_reverse, charpoly_natDegree_eq_dim,
      revAt_le (Nat.sub_le _ _), Nat.sub_sub_self h]
  rw [← coeffs, ← coeffs, rev, comp_C_mul_X_coeff, mul_comm]

end New

/-! ## Diagonalisation and Sylvester's law of inertia -/

section SylvesterInertia

open Matrix Equiv Int Finset ComplexOrder Module.End

namespace New

variable {n : Type*} [Fintype n] [DecidableEq n] {g h : Matrix n n ℂ}

/-- Eigenvectors for distinct eigenvalues are independent (interpolation), so they are a basis in
which `g` is diagonal. -/
lemma isConj_diagonal_of_isRoot_charpoly {x : n ↪ ℂ} (hg : ∀ i : n, g.charpoly.IsRoot (x i)) :
    IsConj (diagonal x) g := by
  have eig : ∀ i : n, ∃ v : n → ℂ, v ≠ 0 ∧ g *ᵥ v = x i • v := by
    intro i
    have h0 : (scalar n (x i) - g).det = 0 := by
      rw [← eval_charpoly]
      exact hg i
    obtain ⟨v, hv, hgv⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine ⟨v, hv, ?_⟩
    have e : scalar n (x i) *ᵥ v = x i • v := by
      funext a
      rw [scalar_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rw [sub_mulVec, e, sub_eq_zero] at hgv
    exact hgv.symm
  choose v hv hgv using eig
  set W : Matrix n n ℂ := of fun a i ↦ v i a with hW
  have pow : ∀ (m : ℕ) (i : n), (g ^ m) *ᵥ v i = x i ^ m • v i := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, hgv, mulVec_smul, ih, smul_smul, ← pow_succ']
  have inj : Function.Injective W.mulVec := by
    have ker : ∀ c : n → ℂ, W *ᵥ c = 0 → c = 0 := by
      intro c hc
      have comb : ∑ i, c i • v i = 0 := by
        rw [← hc]
        funext a
        simp [mulVec, dotProduct, hW, mul_comm, Finset.sum_apply]
      have each : ∀ a : n, (fun i ↦ c i * v i a) = 0 := by
        intro a
        refine eq_zero_of_forall_sum_mul_pow (x := x) x.injective _ fun m ↦ ?_
        have h0 := congrArg (fun u ↦ ((g ^ m) *ᵥ u) a) comb
        simp only [mulVec_sum, mulVec_smul, pow, mulVec_zero, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply] at h0
        rw [← h0]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      funext i
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (hv i)
      exact (mul_eq_zero.1 (congrFun (each a) i)).resolve_right ha
    intro c c' h
    exact sub_eq_zero.1 (ker _ (by rw [mulVec_sub, h, sub_self]))
  have unit : IsUnit W := mulVec_injective_iff_isUnit.1 inj
  have conj : W * diagonal x = g * W := by
    ext a i
    have h0 : (g *ᵥ v i) a = x i * v i a := by rw [hgv]; rfl
    rw [mul_diagonal, mul_comm]
    exact h0.symm
  exact ⟨unit.unit, by rwa [SemiconjBy, unit.unit_spec]⟩

/-- A subspace on which the form is positive cannot meet one on which it is not. -/
lemma card_positive_le {s t : n → ℤˣ} (h_form : hᴴ * signMatrix s * h = signMatrix t) :
    Fintype.card {j // t j = 1} ≤ Fintype.card {i // s i = 1} := by
  let E : ({j // t j = 1} → ℂ) →ₗ[ℂ] (n → ℂ) := Function.ExtendByZero.linearMap ℂ ℂ Subtype.val
  let L : ({j // t j = 1} → ℂ) →ₗ[ℂ] ({i // s i = 1} → ℂ) :=
    LinearMap.funLeft ℂ ℂ Subtype.val ∘ₗ h.mulVecLin ∘ₗ E
  have form : ∀ (r : n → ℤˣ) (w : n → ℂ),
      (star w ⬝ᵥ signMatrix r *ᵥ w).re = ∑ i, ((r i : ℤ) : ℝ) * ‖w i‖ ^ 2 := by
    intro r w
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have e : (signMatrix r *ᵥ w) i = ((r i : ℤ) : ℂ) * w i := by
      rw [signMatrix, mulVec_diagonal]
    have e2 : star w i * (((r i : ℤ) : ℂ) * w i) = ((((r i : ℤ) : ℝ) * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.conj_mul', Pi.star_apply, Complex.star_def]
      ring
    rw [e, e2, Complex.ofReal_re]
  have inj : Function.Injective L := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun y hy ↦ ?_)
    set w : n → ℂ := E y with hw
    have inside : ∀ j : {j // t j = 1}, w j = y j := fun j ↦
      Subtype.val_injective.extend_apply y 0 j
    have outside : ∀ i, t i ≠ 1 → w i = 0 := fun i hi ↦
      Function.extend_apply' y (0 : n → ℂ) i fun ⟨j, hj⟩ ↦ hi (hj ▸ j.2)
    have pos : (star w ⬝ᵥ signMatrix t *ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
      rw [form]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : t i = 1
      · simp [hi]
      · simp [outside i hi]
    have neg : (star (h *ᵥ w) ⬝ᵥ signMatrix s *ᵥ (h *ᵥ w)).re ≤ 0 := by
      rw [form]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      rcases Int.units_eq_one_or (s i) with hi | hi
      · have h0 : (h *ᵥ w) i = 0 := congrFun hy ⟨i, hi⟩
        simp [h0]
      · simp [hi]
    rw [← h_form, New.star_dotProduct_conj_mulVec] at pos
    rw [pos] at neg
    have zero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
      (le_antisymm neg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    funext j
    rw [← inside, Pi.zero_apply]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (zero _ (Finset.mem_univ _)))
  have dim := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at dim

/-- Sylvester's law of inertia: the numbers of positive signs agree. -/
lemma sylvester_law_of_inertia {s t : n → ℤˣ} (h_form : hᴴ * signMatrix s * h = signMatrix t) :
    ∃ τ : Perm n, ∀ j : n, s (τ j) = t j := by
  have det_t : (signMatrix t).det ≠ 0 := by
    intro h0
    have e := congrArg det (signMatrix_mul_self t)
    rw [det_mul, h0, det_one, mul_zero] at e
    exact zero_ne_one e
  have hdet : IsUnit h.det := by
    refine isUnit_iff_ne_zero.2 fun h0 ↦ det_t ?_
    rw [← h_form, det_mul, h0, mul_zero]
  have back : (h⁻¹)ᴴ * signMatrix t * h⁻¹ = signMatrix s := by
    have h1 : h * h⁻¹ = 1 := mul_nonsing_inv _ hdet
    have h2 : (h⁻¹)ᴴ * hᴴ = 1 := by rw [← conjTranspose_mul, h1, conjTranspose_one]
    calc (h⁻¹)ᴴ * signMatrix t * h⁻¹ = ((h⁻¹)ᴴ * hᴴ) * signMatrix s * (h * h⁻¹) := by
          rw [← h_form]; simp only [Matrix.mul_assoc]
      _ = signMatrix s := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  have pos : Fintype.card {j // t j = 1} = Fintype.card {i // s i = 1} :=
    le_antisymm (card_positive_le h_form) (card_positive_le back)
  have neg_iff : ∀ r : n → ℤˣ, ∀ i, r i = -1 ↔ ¬r i = 1 := by
    intro r i
    rcases Int.units_eq_one_or (r i) with h | h <;> rw [h] <;> decide
  have fib : ∀ c : ℤˣ, Fintype.card {j // t j = c} = Fintype.card {i // s i = c} := by
    intro c
    rcases Int.units_eq_one_or c with rfl | rfl
    · exact pos
    · rw [Fintype.card_congr (Equiv.subtypeEquivRight (neg_iff t)),
        Fintype.card_congr (Equiv.subtypeEquivRight (neg_iff s)),
        Fintype.card_subtype_compl, Fintype.card_subtype_compl, pos]
  exact ⟨Equiv.ofFiberEquiv fun c ↦ Fintype.equivOfCardEq (fib c),
    fun j ↦ Equiv.ofFiberEquiv_map _ j⟩

end New

end SylvesterInertia
