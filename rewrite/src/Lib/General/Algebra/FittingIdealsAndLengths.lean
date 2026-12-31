import Lib.General.LinearAlgebra.HermiteForm

/-!
# Relations, staircase lengths and Fitting ideals

Model: a length is the number of steps of a longest "staircase" of vectors, each outside the span of
the earlier ones (and of the subspace divided out).  Over a discrete valuation ring lengths are
compared with the valuation of a determinant (the index of a lattice); the Fitting ideal is the
ideal of all maximal minors of the relation rows.
-/

noncomputable section

namespace New

open Matrix Module Submodule LinearMap IsDiscreteValuationRing

variable {O O' Γ n A : Type*} [CommRing O] [CommRing O'] [Fintype n] [DecidableEq n] [Ring A]
  {m M M' : Type*} [Fintype m] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) (R : Set (Γ →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]
  {B' : Type*} [AddCommGroup B'] [Module O B']
  {c : Γ → n → B} (φ : B →ₗ[O] B') (e : O →+* O') (Z : Submodule O (Γ → n → O))
  {S' T' : Submodule A M'} (f : M →ₗ[A] M') {a p : O}

/-- A discrete valuation ring. -/
class DVR (O : Type*) [CommRing O] extends IsDomain O, IsDiscreteValuationRing O

/-- Residues modulo `a`. -/
abbrev QuotSpan (a : O) : Type _ := O ⧸ Ideal.span {a}

/-- The integers of a finite extension of `ℚ_ℓ`. -/
class PadicIntegerRing (O : Type*) (ℓ : outParam ℕ) [Fact ℓ.Prime]
    [CommRing O] extends Algebra ℤ_[ℓ] O, DVR O, CharZero O, Free ℤ_[ℓ] O, Module.Finite ℤ_[ℓ] O,
  Ring.HasFiniteQuotients O

instance [h : Ring.HasFiniteQuotients O] [NeZero a] : Finite (QuotSpan a) :=
  h.finiteQuotient (by simp [NeZero.ne])

/-! ### Linear relations with matrix coefficients -/

/-- The value `∑ γ, f γ • c γ` of a relation `f` on a function `c`. -/
def relEval : (Γ →₀ Matrix n n O) →ₗ[Matrix n n O] (Γ → n → B) →ₗ[O] n → B :=
  (Finsupp.bilinearCombination (Matrix n n O) O).flip

lemma relEval_apply (f : Γ →₀ Matrix n n O) (c : Γ → n → B) :
    relEval B f c = f.sum fun γ x ↦ x • c γ := rfl

/-- Solutions of the homogeneous system `R`. -/
def obeying : Submodule O (Γ → n → B) := ⨅ f ∈ R, LinearMap.ker (relEval B f)

/-- Change of coefficients, entry by entry. -/
def mapRel (f : Γ →₀ Matrix n n O) : Γ →₀ Matrix n n O' := f.mapRange e.mapMatrix (by simp)

/-- All linear relations satisfied by every element of `Z`. -/
def relationsOn : Set (Γ →₀ Matrix n n O) := {f | ∀ z ∈ Z, relEval O f z = 0}

variable {R B Z}

lemma mem_obeying : c ∈ obeying R B ↔ ∀ f ∈ R, relEval B f c = 0 := by simp [obeying]

lemma comp_mem_obeying_iff :
    (fun g i ↦ φ (c g i)) ∈ obeying R B' ↔ ∀ f ∈ R, ∀ i, φ (relEval B f c i) = 0 := by
  have h : ∀ f : Γ →₀ Matrix n n O,
      relEval B' f (fun g i ↦ φ (c g i)) = fun i ↦ φ (relEval B f c i) := by
    intro f; funext i
    simp [relEval_apply, Finsupp.sum, Matrix.smul_def', Finset.sum_apply, map_sum, map_smul,
      Matrix.mulVec, dotProduct]
    sorry -- entrywise: φ commutes with the matrix action ∑ⱼ xᵢⱼ • c γ j
  simp [mem_obeying, h, funext_iff]

lemma mkQ_mem_obeying_relationsOn (z : Γ → n → O) (hz : z ∈ Z) :
    (fun g i ↦ (Ideal.span {a}).mkQ (z g i)) ∈ obeying (relationsOn Z) (QuotSpan a) :=
  (comp_mem_obeying_iff _).2 fun f hf i ↦ by rw [hf z hz]; simp

/-- Cocycle equations `c(gh) = c g + ρ g • c h`, one relation for each pair. -/
def cocycleRelations [Mul Γ] (ρ : Γ → Matrix n n O) : Set (Γ →₀ Matrix n n O) :=
  {f | ∃ g h : Γ, f = .single (g * h) 1 - .single g 1 - .single h (ρ g)}

lemma mem_obeying_cocycleRelations [Mul Γ] {ρ : Γ → Matrix n n O} :
    c ∈ obeying (cocycleRelations ρ) B ↔ ∀ g h : Γ, c (g * h) = c g + ρ g • c h := by
  have key : ∀ g h : Γ,
      relEval B (.single (g * h) 1 - .single g 1 - .single h (ρ g)) c
        = c (g * h) - (c g + ρ g • c h) := by
    intro g h
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
    simp [relEval_apply, sub_sub]
  rw [mem_obeying]
  constructor
  · intro H g h
    exact sub_eq_zero.1 ((key g h).symm.trans (H _ ⟨g, h, rfl⟩))
  · rintro H f ⟨g, h, rfl⟩
    rw [key, H g h, sub_self]

/-! ### Staircase lengths -/

/-- `k` vectors of `S`, each outside `T` plus the span of the previous ones. -/
def Staircase (k : ℕ) : Prop :=
  ∃ x : Fin k → M, (∀ i, x i ∈ S) ∧ ∀ i, x i ∉ T ⊔ span A (x '' Set.Iio i)

/-- The length of `S` modulo `T`: the number of steps of the longest staircase. -/
def relLength : ℕ∞ := sSup ((fun k : ℕ ↦ (k : ℕ∞)) '' {k | Staircase S T k})

/-- Staircases are chains of submodules, so this is the usual length of `S / (S ∩ T)`. -/
lemma relLength_eq_length : relLength S T = length A (S ⧸ T.submoduleOf S) := by
  sorry -- a staircase gives the chain `T + ⟨x₀,…,xᵢ⟩`; a chain gives a staircase by one new vector per step

variable {S T}

/-- A linear map which sends `S` into `S'` and detects `T` through `T'` carries staircases to
staircases. -/
lemma relLength_le_of_mapsTo (h_maps : ∀ x ∈ S, f x ∈ S') (h_back : ∀ x ∈ S, f x ∈ T' → x ∈ T) :
    relLength S T ≤ relLength S' T' := by
  refine sSup_le_sSup (Set.image_mono ?_)
  rintro k ⟨x, hxS, hx⟩
  refine ⟨fun i ↦ f (x i), fun i ↦ h_maps _ (hxS i), fun i hi ↦ hx i ?_⟩
  have himg : (fun j ↦ f (x j)) '' Set.Iio i = f '' (x '' Set.Iio i) := by rw [Set.image_image]
  rw [himg, Submodule.span_image] at hi
  obtain ⟨t, ht, w, hw, htw⟩ := Submodule.mem_sup.1 hi
  obtain ⟨u, hu, rfl⟩ := hw
  have huS : u ∈ S := span_le.2 (by rintro _ ⟨j, -, rfl⟩; exact hxS j) hu
  have hfxu : f (x i - u) ∈ T' := by rw [map_sub, ← htw]; simpa using ht
  exact mem_sup.2 ⟨x i - u, h_back _ (S.sub_mem (hxS i) huS) hfxu, u, hu, sub_add_cancel _ _⟩

lemma relLength_mono {S' T' : Submodule A M} (hS : S ≤ S') (hT : T' ≤ T) :
    relLength S T ≤ relLength S' T' :=
  relLength_le_of_mapsTo .id (fun _ hx ↦ hS hx) fun _ _ hx ↦ hT hx

@[simp]
lemma relLength_eq_zero : relLength S T = 0 ↔ S ≤ T := by
  rw [relLength_eq_length]; simp [length_eq_zero_iff, Submodule.subsingleton_quotient_iff_eq_top,
    Submodule.submoduleOf]

variable (S T)

lemma relLength_ker : relLength S (LinearMap.ker f) = length A (S.map f) := by
  have hk : (LinearMap.ker f).submoduleOf S = LinearMap.ker (f.domRestrict S) := by
    ext x; simp [submoduleOf]
  rw [relLength_eq_length, hk, (f.domRestrict S).quotKerEquivRange.length_eq,
    LinearMap.range_domRestrict]

lemma relLength_eq_length_map_mkQ : relLength S T = length A (S.map T.mkQ) := by
  rw [← relLength_ker, ker_mkQ]

lemma relLength_comap : relLength S (Submodule.comap f T') = relLength (S.map f) T' := by
  rw [relLength_eq_length_map_mkQ (S.map f) T', ← Submodule.map_comp, ← relLength_ker,
    LinearMap.ker_comp, ker_mkQ]

lemma relLength_add_length_inf : relLength S T + length A ↥(S ⊓ T) = length A S := by
  have ex : Function.Exact (inclusion (inf_le_left : S ⊓ T ≤ S)) (T.submoduleOf S).mkQ := by
    rw [LinearMap.exact_iff, ker_mkQ, range_inclusion]; simp [submoduleOf]
  rw [relLength_eq_length, add_comm,
    length_eq_add_of_exact _ _ (inclusion_injective _) (mkQ_surjective _) ex]

/-- Coordinates modulo each `T i` embed `S / (S ∩ ⋂ T i)` in a product. -/
lemma relLength_iInf_le (T : m → Submodule A M) :
    relLength S (⨅ i, T i) ≤ ∑ i, relLength S (T i) := by
  simp only [relLength_eq_length]
  let π : S →ₗ[A] ∀ i, S ⧸ (T i).submoduleOf S := LinearMap.pi fun i ↦ mkQ _
  have hk : LinearMap.ker π = (⨅ i, T i).submoduleOf S := by
    ext x; simp [π, submoduleOf, funext_iff, Submodule.Quotient.mk_eq_zero]
  rw [← hk, π.quotKerEquivRange.length_eq, ← length_pi_of_fintype]
  exact length_le_of_injective (LinearMap.range π).subtype (Submodule.injective_subtype _)

@[simp]
lemma relLength_bot : relLength S ⊥ = length A S := by
  rw [← LinearMap.ker_id, relLength_ker, S.map_id]

variable {S T}

lemma length_mono (h_le : S ≤ T) : length A S ≤ length A T :=
  length_le_of_injective (inclusion h_le) (inclusion_injective h_le)

lemma length_le_of_le_map (S : Submodule A M) (h_le : T' ≤ Submodule.map f S) :
    length A T' ≤ length A S :=
  (length_mono h_le).trans (length_le_of_surjective _ (f.submoduleMap_surjective S))

/-! ### Residues modulo `a` -/

lemma smul_quot_eq_zero_of_dvd (h_dvd : a ∣ p) (b : QuotSpan a) : p • b = 0 := by
  simp [Algebra.smul_def, (Ideal.Quotient.eq_zero_iff_dvd a p).2 h_dvd]

lemma Selmer.nsmul_quot_eq_zero {ℓ M : ℕ} (h_dvd : a ∣ (ℓ : O) ^ M) :
    ∀ x : QuotSpan a, ℓ ^ M • x = 0 :=
  mod_cast smul_quot_eq_zero_of_dvd h_dvd

variable [DVR O]

@[simp]
lemma length_quot_span_eq_addVal : length O (QuotSpan a) = addVal O a := Ring.ord_eq_addVal a

lemma addVal_prod (f : m → O) : addVal O (∏ i, f i) = ∑ i, addVal O (f i) := by
  classical
  have : ∀ s : Finset m, addVal O (∏ i ∈ s, f i) = ∑ i ∈ s, addVal O (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, addVal_mul, ih]
  exact this _

/-! ### Determinants as lattice indices -/

/-- The index of the lattice `M Oⁿ` in `Oⁿ` has valuation `v(det M)`. -/
lemma length_coker_eq_addVal_det (M : Matrix n n O) :
    length O ((n → O) ⧸ LinearMap.range M.mulVecLin) = addVal O M.det := by
  sorry -- Smith normal form M = Q·diag(a)·P: the cokernel is ∏ O/aᵢ and ∑ v(aᵢ) = v(det M)

/-- Solutions of `M v ≡ 0 (mod p)` embed, through `v ↦ M v / p`, into `Oⁿ / M Oⁿ`. -/
lemma length_ker_le_addVal_det (M : Matrix n n O) (p : O) :
    length O (LinearMap.ker (M • 1 : End O (n → QuotSpan p))) ≤ addVal O M.det := by
  by_cases hM : M.det = 0
  · simp [hM]
  rw [← length_coker_eq_addVal_det]
  sorry -- lift v, write M ṽ = p w, send v ↦ [w]; well defined and injective since M is injective

lemma OddPart.length_le_of_detecting_points {n : m → ℕ} {q : m → Γ} {Z : Submodule O (Γ → B)}
    (e : B ≃ₗ[O] QuotSpan p) (h_kill : ∀ z ∈ Z, ∀ i, n i • z (q i) = 0)
    (h_detect : ∀ z ∈ Z, (∀ i, z (q i) = 0) → z = 0) :
    length O Z ≤ addVal O (∏ i, n i : ℕ) := by
  classical
  let ev : (Γ → B) →ₗ[O] m → QuotSpan p := LinearMap.pi fun i ↦ e.toLinearMap ∘ₗ LinearMap.proj (q i)
  let D : Matrix m m O := Matrix.diagonal fun i ↦ (n i : O)
  have h_mem : ∀ z ∈ Z, ev z ∈ LinearMap.ker (D • 1 : End O (m → QuotSpan p)) := by
    intro z hz
    rw [LinearMap.mem_ker]; funext i
    have := congrArg e (h_kill z hz i)
    rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul O] at this
    sorry -- row i of diag(n) applied to ev z is (n i) • e (z (q i))
  have inj : Function.Injective (ev.restrict h_mem) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    refine Subtype.ext (h_detect _ z.2 fun i ↦ e.injective ?_)
    simpa [ev] using congrFun (congrArg Subtype.val hz) i
  calc length O Z ≤ _ := length_le_of_injective _ inj
    _ ≤ addVal O D.det := length_ker_le_addVal_det D p
    _ = _ := by simp [D, Matrix.det_diagonal]

lemma length_obeying_relationsOn_le [Nonempty n] [Module.Finite O Z] :
    length O (obeying (relationsOn (n := n) Z) B) ≤ finrank O Z * length O B := by
  sorry -- a solution is a linear map on the space of relations modulo those vanishing on Z, free of rank ≤ rank Z

/-- A lattice `L ⊇ a Oⁿ` has a basis matrix `M`, and `L` is the orthogonal of a module `S` of
vectors mod `a` of length at least `v(det M)` (the dual lattice). -/
lemma exists_matrix_addVal_det_le_length (L : Submodule O (n → O)) (ha : a ≠ 0)
    (h_smul : ∀ v : n → O, a • v ∈ L) :
    ∃ M : Matrix n n O, ∃ S : Submodule O (n → QuotSpan a),
      (∀ i, M i ∈ L) ∧ (∀ v : n → O, v ∈ L ↔ ∀ w ∈ S, ∑ j, v j • w j = 0) ∧
      addVal O M.det ≤ length O S := by
  sorry -- rows of M a basis of L, N M = a·1, S = columns of N mod a; [Oⁿ : M] = |S|

end New

/-! ## Staircases over `ℤ_p` -/

section RelativeLength

open Module Submodule

namespace New.Lift

variable {p : ℕ} {V : Type*} [Fact p.Prime] [AddCommGroup V] [Module ℤ_[p] V]
  {L L' L'' : Submodule ℤ_[p] V} {m n : ℕ}

lemma relLength_trans (h_left : relLength L L' ≤ m) (h_right : relLength L' L'' ≤ n) :
    relLength L L'' ≤ ↑(m + n) := by
  let π := L''.mkQ
  calc relLength L L''
      = relLength (L.map π) (L'.map π) + length ℤ_[p] ↥(L.map π ⊓ L'.map π) := by
        rw [relLength_eq_length_map_mkQ, relLength_add_length_inf]
    _ ≤ relLength L L' + relLength L' L'' := by
        refine add_le_add ?_ ((length_mono inf_le_right).trans_eq
          (relLength_eq_length_map_mkQ _ _).symm)
        rw [← relLength_comap]
        exact relLength_mono le_rfl (le_comap_map π L')
    _ ≤ ↑(m + n) := by rw [Nat.cast_add]; exact add_le_add h_left h_right

/-- Killed by `p` modulo `L'` and every `m + 1` vectors dependent: at most `m` steps. In a relation
with some unit coefficient, look at the last coefficient not divisible by `p`. -/
lemma relLength_le_of_prime_smul_mem {T : Submodule ℤ_[p] V}
    (h_kill : ∀ x ∈ T, (p : ℤ_[p]) • x ∈ L')
    (h_rel : ∀ x : Fin (m + 1) → T, ∃ (a : Fin (m + 1) → ℤ_[p]) (j : Fin (m + 1)),
      a j = 1 ∧ ∑ i, a i • (x i : V) ∈ L') :
    relLength T L' ≤ m := by
  refine sSup_le ?_
  rintro _ ⟨k, ⟨x, hxT, hx⟩, rfl⟩
  refine Nat.cast_le.2 (not_lt.1 fun hk ↦ ?_)
  let y : Fin (m + 1) → T := fun i ↦ ⟨x (Fin.castLE hk i), hxT _⟩
  obtain ⟨a, j, haj, hsum⟩ := h_rel y
  classical
  let U := Finset.univ.filter fun i ↦ IsUnit (a i)
  have hU : U.Nonempty := ⟨j, by simp [U, haj]⟩
  set i := U.max' hU with hi
  have hai : IsUnit (a i) := (Finset.mem_filter.1 (U.max'_mem hU)).2
  let W := L' ⊔ span ℤ_[p] (x '' Set.Iio (Fin.castLE hk i))
  have hother : ∀ l ∈ Finset.univ.erase i, a l • (y l : V) ∈ W := by
    intro l hl
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with h | h
    · exact mem_sup_right (smul_mem _ _ (subset_span ⟨_, by simpa [Fin.lt_def] using h, rfl⟩))
    · have hnu : ¬ IsUnit (a l) := fun hu ↦
        absurd (U.le_max' l (by simp [U, hu])) (not_le.2 h)
      have : (p : ℤ_[p]) ∣ a l := by
        rw [← PadicInt.norm_lt_one_iff_dvd]; exact PadicInt.not_isUnit_iff.1 hnu
      obtain ⟨b, hb⟩ := this
      rw [hb, mul_comm, mul_smul]
      exact mem_sup_left (smul_mem _ _ (h_kill _ (y l).2))
  have hi_mem : a i • (y i : V) ∈ W := by
    have := W.sub_mem (mem_sup_left hsum) (W.sum_mem hother)
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_right] at this
  exact hx (Fin.castLE hk i) ((W.smul_mem_iff_of_isUnit hai).1 hi_mem)

/-- `p^t L ⊆ L'` and the dependence property on the `p`-torsion layers give length `≤ t m`. -/
lemma relLength_le_of_relations (t : ℕ) (h_kill : ∀ x ∈ L, p ^ t • x ∈ L')
    (h_rel : ∀ x : Fin (m + 1) → V,
      (∀ j, x j ∈ L ∧ (p : ℤ_[p]) • x j ∈ L') →
      ∃ (a : Fin (m + 1) → ℤ_[p]) (j : Fin (m + 1)), a j = 1 ∧ ∑ i, a i • x i ∈ L') :
    relLength L L' ≤ ↑(t * m) := by
  induction t generalizing L' with
  | zero =>
    have : relLength L L' = 0 := relLength_eq_zero.2 fun x hx ↦ by simpa using h_kill x hx
    simp [this]
  | succ t ih =>
    let T : Submodule ℤ_[p] V := L ⊓ L'.comap (LinearMap.lsmul ℤ_[p] V p)
    have htop : relLength L T ≤ ↑(t * m) := by
      refine ih (fun x hx ↦ ⟨nsmul_mem hx _, ?_⟩) fun x hx ↦ ?_
      · simpa [pow_succ', mul_smul, Nat.cast_smul_eq_nsmul] using h_kill x hx
      · obtain ⟨a, j, haj, hs⟩ := h_rel (fun i ↦ (p : ℤ_[p]) • x i)
          fun i ↦ ⟨(hx i).2.1, (hx i).2.2⟩
        refine ⟨a, j, haj, sum_mem fun i _ ↦ smul_mem _ _ (hx i).1, ?_⟩
        simpa [Finset.smul_sum, smul_comm (p : ℤ_[p])] using hs
    have hbot : relLength T L' ≤ m :=
      relLength_le_of_prime_smul_mem (fun x hx ↦ hx.2) fun x ↦
        h_rel (fun i ↦ x i) fun i ↦ ⟨(x i).2.1, (x i).2.2⟩
    simpa [add_one_mul] using relLength_trans htop hbot

end New.Lift

end RelativeLength

/-! ## The ideal of maximal minors -/

namespace New.Selmer

section FittingIdeal

open Matrix Submodule Function

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (N : Submodule R (ι → R))

/-- All determinants of square matrices whose rows are relations. -/
def fittingIdeal : Ideal R := Ideal.span (det '' {B : Matrix ι ι R | ∀ i, B i ∈ N})

variable {N}

/-- Reducing the rows modulo `I` reduces the minors modulo `I`. -/
lemma fittingIdeal.sup_smul_top_le {I : Ideal R} :
    fittingIdeal (N ⊔ I • ⊤) ≤ fittingIdeal N ⊔ I := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨B, hB, rfl⟩
  choose u hu w hw h using fun i ↦ mem_sup.1 (hB i)
  have hw0 : ∀ i j, Ideal.Quotient.mk I (w i j) = 0 := fun i j ↦
    Ideal.Quotient.eq_zero_iff_mem.2
      (by simpa using smul_top_le_comap_smul_top I (LinearMap.proj j) (hw i))
  have hred : (Ideal.Quotient.mk I).mapMatrix B = (Ideal.Quotient.mk I).mapMatrix (of u) := by
    ext i j; simp [← h i, hw0]
  have hd : det B - det (of u) ∈ I := by
    rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det, hred]
  exact mem_sup.2 ⟨_, Ideal.subset_span ⟨of u, hu, rfl⟩, _, hd, add_sub_cancel _ _⟩

/-- A determinant with rows in `N` or equal to `v`, where `r v ∈ N`, costs at most the factor `r`:
two rows equal to `v` give volume zero. -/
lemma mul_det_mem_fittingIdeal {r : R} {v : ι → R} (h_smul : r • v ∈ N) {s : Matrix ι ι R}
    (hs : ∀ i, s i ∈ N ∨ s i = v) : r * det s ∈ fittingIdeal N := by
  by_cases h : ∀ i, s i ∈ N
  · exact Ideal.mul_mem_left _ r (Ideal.subset_span ⟨s, h, rfl⟩)
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hiv := (hs i).resolve_left hi
  by_cases h2 : ∃ j, j ≠ i ∧ s j = v
  · obtain ⟨j, hj, hjv⟩ := h2
    simp [det_zero_of_row_eq hj (hjv.trans hiv.symm)]
  refine Ideal.subset_span ⟨s.updateRow i (r • s i), fun j ↦ ?_, by simp [det_updateRow_smul]⟩
  by_cases hj : j = i
  · subst hj; simpa [hiv] using h_smul
  · simpa [hj] using (hs j).resolve_right fun hv ↦ h2 ⟨j, hj, hv⟩

/-- Adding the relation `v` with `r v ∈ N`: expand each row `nᵢ + cᵢ v` by multilinearity. -/
lemma fittingIdeal.mul_mem_of_smul_mem {r : R} {v : ι → R} (h_smul : r • v ∈ N) :
    ∀ d ∈ fittingIdeal (N ⊔ R ∙ v), r * d ∈ fittingIdeal N := by
  intro d hd
  refine Submodule.span_induction (p := fun d _ ↦ r * d ∈ fittingIdeal N) ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ c hx) hd
  rintro _ ⟨B, hB, rfl⟩
  choose u hu w hw h using fun i ↦ mem_sup.1 (hB i)
  choose c hc using fun i ↦ mem_span_singleton.1 (hw i)
  have hB' : B = of ((fun i ↦ c i • v) + u) := by
    ext i j; simp [← h i, ← hc i, add_comm]
  have hexp : det B = ∑ s : Finset ι, det (of (s.piecewise (fun i ↦ c i • v) u)) := by
    rw [hB']
    exact detRowAlternating.toMultilinearMap.map_add_univ (fun i ↦ c i • v) u
  rw [hexp, Finset.mul_sum]
  refine sum_mem fun s _ ↦ ?_
  have hfac : det (of (s.piecewise (fun i ↦ c i • v) u))
      = (∏ i ∈ s, c i) * det (of (s.piecewise (fun _ ↦ v) u)) := by
    sorry -- take the scalar cᵢ out of each row i ∈ s (multilinearity)
  rw [hfac, mul_left_comm]
  refine Ideal.mul_mem_left _ _ (mul_det_mem_fittingIdeal h_smul fun i ↦ ?_)
  by_cases hi : i ∈ s
  · exact Or.inr (by simp [hi])
  · exact Or.inl (by simpa [hi] using hu i)

/-- Iterating along an ordered filtration: the factors multiply. -/
lemma fittingIdeal.exists_ge_mul_prod_mem {J : Type*} [LinearOrder J] {I : Finset J} {v : J → ι → R}
    (r : J → R)
    (h_step : ∀ j ∈ I, ∀ K : Submodule R (ι → R), N ≤ K → ↑I ∩ Set.Iio j ⊆ v ⁻¹' K →
      r j • v j ∈ K) :
    ∃ K : Submodule R (ι → R), N ≤ K ∧ ↑I ⊆ v ⁻¹' K ∧
      ∀ d ∈ fittingIdeal K, d * ∏ j ∈ I, r j ∈ fittingIdeal N := by
  induction I using Finset.induction_on_max with
  | empty => exact ⟨N, le_rfl, by simp, by simp⟩
  | insert e s h_max ih =>
    obtain ⟨K, hNK, hsK, hK⟩ := ih fun j hj K hNK hb ↦
      h_step j (Finset.mem_insert_of_mem hj) K hNK fun i ⟨hi, hij⟩ ↦ hb ⟨by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact absurd (h_max j hj) (not_lt.2 (le_of_lt hij))
        · exact hi, hij⟩
    have he : r e • v e ∈ K := h_step e (Finset.mem_insert_self e s) K hNK fun i ⟨hi, hie⟩ ↦
      hsK ((Finset.mem_insert.1 hi).resolve_left (ne_of_lt hie))
    refine ⟨K ⊔ R ∙ v e, le_sup_of_le_left hNK, ?_, fun d hd ↦ ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact mem_sup_right (mem_span_singleton_self _)
      · exact mem_sup_left (hsK hi)
    · have hes : e ∉ s := fun h ↦ lt_irrefl e (h_max e h)
      rw [Finset.prod_insert hes, ← mul_assoc, mul_comm d]
      exact hK _ (mul_mem_of_smul_mem he d hd)

end FittingIdeal

/-! ## Linear forms modulo `p` -/

section FittingDuality

open Submodule Module IsDiscreteValuationRing

variable {O R G n ι : Type} [CommRing O] [DVR O] [CommRing R] [Algebra O R]
  (Φ : (n → O) →ₗ[O] ι → R) (z : G → n → O) (N : Submodule R (ι → R)) (p : O)

/-- Values on the points `z g` of the linear forms mod `p` which vanish on `Φ⁻¹ N`. -/
def formsMod : Submodule O (G → Unit → QuotSpan p) where
  carrier := {f | ∃ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p,
    (∀ v, Φ v ∈ N → Ψ v = 0) ∧ Ψ ∘ z = f}
  zero_mem' := ⟨0, by simp, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, fun v hv ↦ by simp [ha v hv, hb v hv], rfl⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    exact ⟨c • a, fun v hv ↦ by simp [ha v hv], rfl⟩

omit [DVR O] in
variable {Φ z N p} in
lemma mem_formsMod {f : G → Unit → QuotSpan p} :
    f ∈ formsMod Φ z N p ↔
      ∃ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, (∀ ⦃v⦄, Φ v ∈ N → Ψ v = 0) ∧ Ψ ∘ z = f :=
  Iff.rfl

omit [DVR O] in
variable {Φ p} in
lemma formsMod_anti {N N' : Submodule R (ι → R)} (h_le : N ≤ N') :
    formsMod Φ z N' p ≤ formsMod Φ z N p := fun _ ⟨Ψ, h, e⟩ ↦
  ⟨Ψ, fun v hv ↦ h v (h_le hv), e⟩

variable {Φ N p}

/-- Duality: the forms vanishing on `Φ⁻¹ N` separate the points outside it. -/
lemma mem_of_forall_form_eq_zero [Fintype n] (hp : p ≠ 0) (hN : ∀ v : n → O, Φ (p • v) ∈ N)
    {v : n → O}
    (h_kill : ∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, (∀ ⦃u⦄, Φ u ∈ N → Ψ u = 0) → Ψ v = 0) :
    Φ v ∈ N := by
  classical
  obtain ⟨-, S, -, hS, -⟩ :=
    exists_matrix_addVal_det_le_length ((N.restrictScalars O).comap Φ) hp hN
  refine (hS v).2 fun w hw ↦ ?_
  let Ψ : (n → O) →ₗ[O] Unit → QuotSpan p := LinearMap.pi fun _ ↦ Fintype.linearCombination O w
  have hΨ : ∀ ⦃u⦄, Φ u ∈ N → Ψ u = 0 := fun u hu ↦ by
    funext x; simpa [Ψ, Fintype.linearCombination_apply] using (hS u).1 hu w hw
  simpa [Ψ, Fintype.linearCombination_apply] using congrFun (h_kill Ψ hΨ) ()

omit [DVR O] in
lemma exists_pow_smul_notMem_and_succ_mem {ϖ : O} {m : ℕ} {v : n → O}
    (hp_pow : Associated p (ϖ ^ m)) (hN : ∀ v : n → O, Φ (p • v) ∈ N) (hvN : Φ v ∉ N) :
    ∃ k : ℕ, Φ (ϖ ^ k • v) ∉ N ∧ Φ (ϖ ^ (k + 1) • v) ∈ N := by
  classical
  obtain ⟨u, hu⟩ := hp_pow
  have hm : Φ (ϖ ^ m • v) ∈ N := by simpa [← hu, mul_smul] using hN ((u : O) • v)
  have hex : ∃ k, Φ (ϖ ^ k • v) ∈ N := ⟨m, hm⟩
  have h0 : Nat.find hex ≠ 0 := fun h ↦ hvN (by simpa [h] using Nat.find_spec hex)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact ⟨k, Nat.find_min hex (by omega), hk ▸ Nat.find_spec hex⟩

lemma map_mkQ_formsMod_lt {O R G n ι : Type} [CommRing O] [DVR O] [CommRing R] [Algebra O R]
    {Φ : (n → O) →ₗ[O] ι → R} (z : G → n → O) {N : Submodule R (ι → R)} {p : O} [Fintype n]
    (hp : p ≠ 0) (hN : ∀ u : n → O, Φ (p • u) ∈ N)
    {N' : Submodule R (ι → R)} (h_le : N ≤ N') {V : Submodule O (G → Unit → QuotSpan p)}
    {v : n → O} (h_kill : ∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, Ψ ∘ z ∈ V → Ψ v = 0) {a : O}
    (h_notMem : Φ (a • v) ∉ N) (h_mem : Φ (a • v) ∈ N') :
    (formsMod Φ z N' p).map V.mkQ < (formsMod Φ z N p).map V.mkQ := by
  refine lt_of_le_not_ge (map_mono (formsMod_anti z h_le)) fun hge ↦ h_notMem ?_
  refine mem_of_forall_form_eq_zero hp hN fun Ψ hΨ ↦ ?_
  obtain ⟨_, ⟨Ψ', hΨ', rfl⟩, he⟩ := mem_map.1 (hge (mem_map_of_mem (f := V.mkQ)
    (mem_formsMod.2 ⟨Ψ, hΨ, rfl⟩)))
  have h := h_kill (Ψ' - Ψ) ((Submodule.Quotient.eq V).1 he)
  rw [LinearMap.sub_apply, sub_eq_zero] at h
  rw [map_smul, ← h, ← map_smul]
  exact hΨ' _ h_mem

/-- The price of a length: some `c` of valuation at most the length modulo `V` carries the Fitting
ideal of an enlargement `K ⊇ N` into that of `N`. -/
lemma fittingIdeal.exists_addVal_le_relLength [Fintype n] (hp : p ≠ 0)
    (hN : ∀ v : n → O, Φ (p • v) ∈ N) [IsNoetherianRing R] [Fintype ι] [DecidableEq ι]
    (V : Submodule O (G → Unit → QuotSpan p)) :
    ∃ (c : O) (K : Submodule R (ι → R)), N ≤ K ∧
      addVal O c ≤ relLength (formsMod Φ z N p) V ∧
      (∀ ⦃v : n → O⦄, (∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, Ψ ∘ z ∈ V → Ψ v = 0) → Φ v ∈ K) ∧
      ∀ d ∈ fittingIdeal K, c • d ∈ fittingIdeal N := by
  induction N using IsNoetherian.induction with | _ N ih => ?_
  by_cases hbase : ∀ v : n → O,
      (∀ Ψ : (n → O) →ₗ[O] Unit → QuotSpan p, Ψ ∘ z ∈ V → Ψ v = 0) → Φ v ∈ N
  · exact ⟨1, N, le_rfl, by simp, hbase, by simp⟩
  push Not at hbase
  obtain ⟨v, hv, hvN⟩ := hbase
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible O
  obtain ⟨m, hm⟩ := associated_pow_irreducible hp hϖ
  obtain ⟨k, hk, hk1⟩ := exists_pow_smul_notMem_and_succ_mem hm hN hvN
  let N' := N ⊔ R ∙ Φ (ϖ ^ k • v)
  obtain ⟨c, K, hK, hlen, hmem, hfit⟩ :=
    ih N' (lt_sup_iff_notMem.2 hk) fun w ↦ mem_sup_left (hN w)
  refine ⟨c * ϖ, K, le_sup_left.trans hK, ?_, hmem, fun d hd ↦ ?_⟩
  · have hdrop := map_mkQ_formsMod_lt z hp hN (le_sup_left : N ≤ N') hv hk
      (mem_sup_right (mem_span_singleton_self _))
    rw [addVal_mul, addVal_uniformizer hϖ]
    refine (add_le_add_left hlen 1).trans ?_
    sorry -- a strictly smaller image has staircase length at least one less
  · have hs : (algebraMap O R ϖ) • Φ (ϖ ^ k • v) ∈ N := by
      simpa [algebraMap_smul, pow_succ', mul_smul] using hk1
    simpa [Algebra.smul_def, mul_assoc, mul_left_comm] using
      mul_mem_of_smul_mem hs _ (hfit d hd)

end FittingDuality

end New.Selmer

end
