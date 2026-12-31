import Lib.General.Algebra.FittingIdealsAndLengths

/-!
# Colength as divisibility of a determinant

Model: vectors `Φ₁, …, Φₙ` are moved by a square matrix `m` (row operations), and the "index" of the
new family is `det m`, the volume factor of the change of box.  `ColengthDvd M N z` says that any
finite family of `M` can be moved into `N` by a matrix whose determinant divides `z`.  Over a
valuation ring divisibility is counting powers of the uniformiser, so this bounds the `l`-part of an
index.  All bounds come from `det (a * b) = det a * det b`, one elementary matrix per congruence,
and Smith normal form (stretching a box along its axes).
-/

namespace New

open Matrix Submodule Finset Pointwise Module

variable {O U V ι : Type*} [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
  {M N P : Submodule O V} {M' N' : Submodule O U} {z z' a : O}

/-! ### Row operations on a family of vectors -/

/-- Performing the row operations `b` and then `a` is performing `a * b`. -/
lemma sum_mul_smul {n : ℕ} (a b : Matrix (Fin n) (Fin n) O) (Φ : Fin n → V) (i : Fin n) :
    ∑ k, (a * b) i k • Φ k = ∑ j, a i j • ∑ k, b j k • Φ k := by
  simp only [mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The identity matrix does nothing. -/
lemma sum_one_smul {n : ℕ} (Φ : Fin n → V) (i : Fin n) :
    ∑ k, (1 : Matrix (Fin n) (Fin n) O) i k • Φ k = Φ i := by
  simp [Matrix.one_apply, ite_smul]

variable (M N z) in
/-- Every finite family of vectors of `M` can be moved into `N` by a square matrix whose determinant
divides `z`: "the index of `N` in `M` divides `z`".  `N ≤ M` is not required. -/
def ColengthDvd : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → V), (∀ k : Fin n, Φ k ∈ M) → ∃ m : Matrix (Fin n) (Fin n) O,
    det m ∣ z ∧ ∀ i : Fin n, ∑ k : Fin n, m i k • Φ k ∈ N

@[simp]
lemma ColengthDvd.of_le (hMN : M ≤ N) : ColengthDvd M N z := fun _ Φ hΦ ↦
  ⟨1, by simp, fun i ↦ by rw [sum_one_smul]; exact hMN (hΦ i)⟩

lemma ColengthDvd.of_dvd (hMN : ColengthDvd M N z) (hz : z ∣ z') : ColengthDvd M N z' := by
  intro n Φ hΦ
  obtain ⟨m, hd, hm⟩ := hMN n Φ hΦ
  exact ⟨m, hd.trans hz, hm⟩

/-- Index bounds multiply along chains: `det (b * a) = det b * det a`. -/
lemma ColengthDvd.trans (hMN : ColengthDvd M N z) (hNP : ColengthDvd N P a) :
    ColengthDvd M P (z * a) := by
  intro n Φ hΦ
  obtain ⟨m, hd, hm⟩ := hMN n Φ hΦ
  obtain ⟨m', hd', hm'⟩ := hNP n (fun i ↦ ∑ k, m i k • Φ k) hm
  refine ⟨m' * m, ?_, fun i ↦ by rw [sum_mul_smul]; exact hm' i⟩
  rw [det_mul, mul_comm z]
  exact mul_dvd_mul hd' hd

/-- Index bounds pull back along a linear map: the same matrix works upstairs. -/
lemma ColengthDvd.comap (hMN : ColengthDvd M N z) (f : U →ₗ[O] V) (hM : M' ≤ M.comap f)
    (hN : ∀ x ∈ M', f x ∈ N → x ∈ N') : ColengthDvd M' N' z := by
  intro n Φ hΦ
  obtain ⟨m, hd, hm⟩ := hMN n (fun k ↦ f (Φ k)) fun k ↦ hM (hΦ k)
  refine ⟨m, hd, fun i ↦ hN _ (M'.sum_mem fun k _ ↦ M'.smul_mem _ (hΦ k)) ?_⟩
  simpa only [map_sum, map_smul] using hm i

/-- Index bounds push forward along a linear map, up to an error lying in the target `N'`. -/
lemma ColengthDvd.map (hMN : ColengthDvd M N z) (f : V →ₗ[O] U) (hM' : M' ≤ M.map f ⊔ N')
    (hN : N.map f ≤ N') : ColengthDvd M' N' z := by
  intro n Φ hΦ
  have split (k : Fin n) : ∃ x ∈ M, ∃ y ∈ N', f x + y = Φ k := by
    obtain ⟨p, ⟨x, hx, rfl⟩, y, hy, h⟩ := mem_sup.1 (hM' (hΦ k))
    exact ⟨x, hx, y, hy, h⟩
  choose x hx y hy hxy using split
  obtain ⟨m, hd, hm⟩ := hMN n x hx
  refine ⟨m, hd, fun i ↦ ?_⟩
  have h : ∑ k, m i k • Φ k = f (∑ k, m i k • x k) + ∑ k, m i k • y k := by
    simp only [map_sum, map_smul, ← sum_add_distrib, ← smul_add, hxy]
  rw [h]
  exact add_mem (hN (mem_map_of_mem (hm i))) (N'.sum_mem fun k _ ↦ N'.smul_mem _ (hy k))

/-- Composition step for operators that are onto modulo `a • M`. -/
lemma ColengthDvd.comp {f : V →ₗ[O] V} (hf_keep : M.map f ≤ M)
    (hf_onto : ColengthDvd M (M.map f ⊔ a • M) z) (hMN : ColengthDvd M (N ⊔ a • M) z') :
    ColengthDvd M (N.map f ⊔ a • M) (z * z') := by
  have h1 : (M.map f) ≤ M.map f ⊔ (N.map f ⊔ a • M) := le_sup_left
  have h2 : a • M ≤ N.map f ⊔ a • M := le_sup_right
  have h3 : (N ⊔ a • M).map f ≤ N.map f ⊔ a • M := by
    rw [Submodule.map_sup, map_pointwise_smul]
    exact sup_le_sup_left (smul_mono_right a hf_keep) _
  exact hf_onto.trans (hMN.map f (sup_le h1 (h2.trans le_sup_right)) h3)

/-! ### Operators onto up to a bounded index -/

/-- `y` keeps `M` and is onto `M` modulo `p ^ n` up to an index dividing `p ^ l`, with `l ≤ c`. -/
def IsOntoUpToColength (p : O) (M : Submodule O V) (n : ℕ) (y : End O V) (c : ℝ) : Prop :=
  M.map y ≤ M ∧ ∃ l : ℕ, l ≤ c ∧ ColengthDvd M (M.map y ⊔ p ^ n • M) (p ^ l)

/-- The exponents add under products of operators. -/
lemma IsOntoUpToColength.prod {s : ℕ} {T : ι → End O V} {t : ι → ℝ} (L : List ι)
    (hT : ∀ l ∈ L, IsOntoUpToColength z M s (T l) (t l)) :
    IsOntoUpToColength z M s (L.map T).prod (L.map t).sum := by
  induction L with
  | nil => simp [IsOntoUpToColength, End.one_eq_id]
  | cons a L ih =>
    obtain ⟨ha_keep, i, hi, ha⟩ := hT a List.mem_cons_self
    obtain ⟨hL_keep, j, hj, hL⟩ := ih fun l hl ↦ hT l (List.mem_cons_of_mem a hl)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    refine ⟨?_, i + j, ?_, ?_⟩
    · rw [End.mul_eq_comp, map_comp]
      exact (map_mono hL_keep).trans ha_keep
    · rw [Nat.cast_add]; exact add_le_add hi hj
    · rw [End.mul_eq_comp, map_comp, pow_add]
      exact ColengthDvd.comp ha_keep ha hL

/-! ### One congruence, then a box -/

/-- In a valuation ring a finite nonempty set of numbers has a member dividing all of them
(the one of smallest valuation). -/
lemma exists_dvd_all [IsDomain O] [ValuationRing O] {κ : Type*} {s : Finset κ} (hs : s.Nonempty)
    (b : κ → O) : ∃ p ∈ s, ∀ k ∈ s, b p ∣ b k := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨i, mem_singleton_self i, by simp⟩
  | cons i s hi _ ih =>
    obtain ⟨p, hp, h⟩ := ih
    rcases ValuationRing.dvd_total (b i) (b p) with hip | hpi
    · refine ⟨i, mem_cons_self i s, fun k hk ↦ ?_⟩
      rcases mem_cons.1 hk with rfl | hk
      exacts [dvd_rfl, hip.trans (h k hk)]
    · refine ⟨p, mem_cons_of_mem hp, fun k hk ↦ ?_⟩
      rcases mem_cons.1 hk with rfl | hk
      exacts [hpi, h k hk]

/-- One linear congruence `a ∣ f x` costs at most `a`: subtract multiples of the pivot (an
elementary matrix, determinant `1`), then stretch the pivot by `a` (a diagonal matrix). -/
lemma colengthDvd_inf_comap_span [IsDomain O] [ValuationRing O] (M : Submodule O V) (f : V →ₗ[O] O)
    (a : O) : ColengthDvd M (M ⊓ Submodule.comap f (Ideal.span {a})) a := by
  intro n Φ hΦ
  obtain rfl | hn := n.eq_zero_or_pos
  · exact ⟨1, by simp, finZeroElim⟩
  classical
  obtain ⟨p, -, hp⟩ := exists_dvd_all (s := univ) ⟨⟨0, hn⟩, mem_univ _⟩ fun k ↦ f (Φ k)
  choose c hc using fun k ↦ hp k (mem_univ k)
  set c' : Fin n → O := Function.update c p 0 with hc'
  set E : Matrix (Fin n) (Fin n) O :=
    1 + replicateCol (Fin 1) (-c') * replicateRow (Fin 1) (Pi.single p 1) with hE
  set D : Matrix (Fin n) (Fin n) O := diagonal (Function.update 1 p a) with hD
  have hdetD : D.det = a := by simp [hD, det_diagonal, prod_update_of_mem]
  have hdetE : E.det = 1 := by
    rw [hE, det_one_add_replicateCol_mul_replicateRow]
    simp [hc']
  have hEΦ (i : Fin n) : ∑ k, E i k • Φ k = Φ i - c' i • Φ p := by
    simp [hE, Matrix.add_apply, mul_apply, add_smul, sum_add_distrib, Matrix.one_apply,
      Pi.single_apply, ite_smul, sub_eq_add_neg]
  have hDΨ (Ψ : Fin n → V) (i : Fin n) :
      ∑ k, D i k • Ψ k = Function.update (1 : Fin n → O) p a i • Ψ i := by
    simp [hD, diagonal_apply, ite_smul]
  refine ⟨D * E, by rw [det_mul, hdetD, hdetE, mul_one], fun i ↦ ?_⟩
  rw [sum_mul_smul, hDΨ, hEΦ]
  refine ⟨M.smul_mem _ (sub_mem (hΦ i) (M.smul_mem _ (hΦ p))), ?_⟩
  rw [SetLike.mem_coe, mem_comap, Ideal.mem_span_singleton]
  obtain rfl | hip := eq_or_ne i p
  · simp [hc']
  · simp [hc', hip, hc i, mul_comm]

/-- A lattice containing the image of the matrix `A` has index dividing `det A` (up to multiples):
write `A = g · diag(d) · g'` and impose the congruences `d_j ∣ (g⁻¹x)_j` one axis at a time. -/
lemma ColengthDvd.of_det_dvd [IsDomain O] [ValuationRing O] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι O} {L : Submodule O (ι → O)} (h_dvd : A.det ∣ z)
    (h_le : LinearMap.range A.mulVecLin ≤ L) : ColengthDvd (⊤ : Submodule O (ι → O)) L z := by
  obtain ⟨g, -, g', -, d, rfl⟩ := isValuationPair_top.smith_normal_form A
  let f (j : ι) : (ι → O) →ₗ[O] O := .proj j ∘ₗ g⁻¹.val.mulVecLin
  let box (s : Finset ι) : Submodule O (ι → O) :=
    ⨅ j ∈ s, Submodule.comap (f j) (Ideal.span {d j})
  have chain (s : Finset ι) : ColengthDvd ⊤ (box s) (∏ j ∈ s, d j) := by
    induction s using Finset.induction with
    | empty => exact .of_le (by simp [box])
    | insert j s hj ih =>
      rw [prod_insert hj, mul_comm]
      have h : box s ⊓ Submodule.comap (f j) (Ideal.span {d j}) = box (insert j s) := by
        simp only [box, Finset.iInf_insert, inf_comm]
      exact h ▸ ih.trans (colengthDvd_inf_comap_span _ (f j) (d j))
  have image : box univ ≤ LinearMap.range (g.val * diagonal d * g'.val).mulVecLin := by
    intro x hx
    simp only [box, mem_iInf, mem_univ, forall_const] at hx
    choose w hw using fun j ↦ Ideal.mem_span_singleton.1 (hx j)
    have h : diagonal d *ᵥ w = g⁻¹.val *ᵥ x :=
      funext fun j ↦ by simpa [f, mulVec_diagonal] using (hw j).symm
    exact ⟨g'⁻¹.val *ᵥ w, by simp [mul_assoc, h]⟩
  have hprod : ∏ j, d j ∣ z := .trans (by simp) h_dvd
  simpa using ((chain univ).of_dvd hprod).trans (of_le (z := 1) (image.trans h_le))

/-- The cube of side `a` in `O ^ ι` has index dividing `a ^ #ι`, its volume. -/
lemma colengthDvd_top_smul_top [IsDomain O] [ValuationRing O] [Fintype ι] [DecidableEq ι] (a : O) :
    ColengthDvd (⊤ : Submodule O (ι → O)) (a • ⊤) (a ^ Fintype.card ι) := by
  refine .of_det_dvd (A := a • (1 : Matrix ι ι O)) (by simp) ?_
  rintro _ ⟨v, rfl⟩
  simpa [smul_mulVec] using smul_mem_pointwise_smul v a ⊤ mem_top

/-- Adding the vectors of `s` to `N` costs at most `z ^ #s` modulo `z`. -/
lemma colengthDvd_sup_span [IsDomain O] [ValuationRing O] (N : Submodule O V) (s : Finset V)
    (z : O) : ColengthDvd (N ⊔ span O (s : Set V)) (N ⊔ z • ⊤) (z ^ #s) := by
  classical
  let comb : (s → O) →ₗ[O] V := Fintype.linearCombination O fun v : s ↦ (v : V)
  have hrange : Submodule.map comb ⊤ = span O s := by simp [comb, Fintype.range_linearCombination]
  have hfree : ColengthDvd (⊤ : Submodule O (s → O)) (z • ⊤) (z ^ #s) := by
    simpa using colengthDvd_top_smul_top (ι := s) z
  refine hfree.map comb (sup_le (le_sup_right.trans' hrange.ge) (le_sup_left.trans le_sup_right)) ?_
  rw [map_pointwise_smul]
  exact (smul_mono_right z le_top).trans le_sup_right

/-! ### Comparison with lengths -/

/-- Over a discrete valuation ring the determinant bound is a length bound: in Smith coordinates
`M / (M ∩ N)` is a quotient of the box `∏ O / a_j`, whose size is `v(∏ a_j) = v(det m)`. -/
lemma ColengthDvd.relLength_le [IsDomain O] [IsDiscreteValuationRing O]
    (hMN : ColengthDvd M N z) (hM : M.FG) :
    relLength M N ≤ length O (O ⧸ Ideal.span {z}) := by
  have : DVR O := {}
  obtain ⟨n, Φ, rfl⟩ := fg_iff_exists_fin_generating_family.1 hM
  obtain ⟨m, hd, hm⟩ := hMN n Φ fun i ↦ subset_span ⟨i, rfl⟩
  obtain ⟨Q, -, R, -, a, rfl⟩ := isValuationPair_top.smith_normal_form m
  -- new generators `Ψ = R Φ`, with `a_j Ψ_j ∈ N`
  let Ψ : Fin n → V := fun j ↦ ∑ k, R.val j k • Φ k
  have kill (j : Fin n) : a j • Ψ j ∈ N := by
    have h : a j • Ψ j = ∑ i, Q⁻¹.val j i • ∑ k, (Q.val * diagonal a * R.val) i k • Φ k := by
      rw [← sum_mul_smul, mul_assoc, Units.inv_mul_cancel_left]
      simp [Ψ, diagonal_mul, mul_smul, Finset.smul_sum]
    rw [h]
    exact N.sum_mem fun i _ ↦ N.smul_mem _ (hm i)
  let π₀ : (Fin n → O) →ₗ[O] V ⧸ N := N.mkQ ∘ₗ Fintype.linearCombination O Ψ
  let K : Submodule O (Fin n → O) := Submodule.pi Set.univ fun j ↦ Ideal.span {a j}
  have hK : K ≤ LinearMap.ker π₀ := by
    intro c hc
    have hmem : ∑ j, c j • Ψ j ∈ N := N.sum_mem fun j _ ↦ by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (hc j (Set.mem_univ j))
      rw [ht, mul_comm, mul_smul]
      exact N.smul_mem _ (kill j)
    simpa [π₀, Fintype.linearCombination_apply, ← Submodule.Quotient.mk_sum] using
      (Submodule.Quotient.mk_eq_zero N).2 hmem
  let e := Submodule.quotientPi fun j : Fin n ↦ (Ideal.span {a j} : Submodule O O)
  let π := K.liftQ π₀ hK ∘ₗ e.symm.toLinearMap
  have onto : (span O (Set.range Φ)).map N.mkQ ≤ .map π ⊤ := by
    rw [map_le_iff_le_comap, span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨e (Submodule.Quotient.mk (R⁻¹.val i)), mem_top, ?_⟩
    have back : ∑ j, R⁻¹.val i j • Ψ j = Φ i := by
      rw [← sum_mul_smul, Units.inv_mul, sum_one_smul]
    simp [π, π₀, Fintype.linearCombination_apply, ← back]
  have hdvd : ∏ j, a j ∣ z := .trans (by simp) hd
  calc relLength (span O (Set.range Φ)) N
    _ ≤ length O (⊤ : Submodule O (∀ j : Fin n, O ⧸ Ideal.span {a j})) :=
      (relLength_eq_length_map_mkQ _ _).trans_le (length_le_of_le_map π ⊤ onto)
    _ = IsDiscreteValuationRing.addVal O (∏ j, a j) := by simp [addVal_prod]
    _ ≤ IsDiscreteValuationRing.addVal O z := IsDiscreteValuationRing.addVal_le_iff_dvd.2 hdvd
    _ = length O (O ⧸ Ideal.span {z}) := length_quot_span_eq_addVal.symm

/-- The length form of `IsOntoUpToColength`. -/
lemma IsOntoUpToColength.exists_relLength_le [IsDomain O] [IsDiscreteValuationRing O] {p : O}
    {n : ℕ} {y : End O V} {c : ℝ} (h_onto : IsOntoUpToColength p M n y c) (hM : M.FG) :
    ∃ l : ℕ, l ≤ c ∧ relLength M (M.map y ⊔ p ^ n • M) ≤ l * length O (O ⧸ Ideal.span {p}) := by
  have : DVR O := {}
  obtain ⟨-, l, hl, h⟩ := h_onto
  exact ⟨l, hl, (h.relLength_le hM).trans_eq (by simp [length_quot_span_eq_addVal])⟩

end New
