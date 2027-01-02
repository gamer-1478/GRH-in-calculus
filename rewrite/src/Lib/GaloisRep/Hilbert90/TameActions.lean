import Lib.General.LinearAlgebra.MatrixPolynomials

/-!
# Hilbert 90 and norms of units for tame actions on Artinian, finite or profinite rings

Model.
* Tameness gives Dedekind independence of the maps `σ^i`, `i < p`, modulo a prime `P ∌ m`; hence
  there are finitely many `a j`, `b j` with `∑ j, b j σ^i (a j) = r δ_{i0}`, `r ∉ P`.
* So every vector is recovered from the averages `∑ i, τ^i (a j • v)`, which are fixed vectors:
  fixed vectors span modulo `P`, and `n` of them form an invertible fixed matrix.
* Over an Artinian ring these local frames are glued with `σ`-fixed scalars (norms of elements
  given by the Chinese remainder theorem).
* Over a profinite ring one takes limits of solutions modulo `N !`.

## Relation to the literature

Hilbert 90 by averaging: J.-P. Serre, *Local Fields*, Ch. X §1; Dedekind–Artin independence of
characters; Galois theory of commutative rings: Chase–Harrison–Rosenberg, Mem. AMS 52 (1965).
-/

section TameDescent

open Matrix Finset Filter Subgroup Nat Function Ideal Quotient MulEquiv Algebra

namespace New

variable {R n B V : Type*} [CommRing R] [CommRing B] [Fintype n] [DecidableEq n]
  {σ : R →+* R} {p : ℕ} {m x : R} {θ : B →+* B} [AddCommGroup V] [Module R V]

/-! ### The five conditions of a tame action -/

lemma IsTameAtLevel.apply_eq_self (h_tame : IsTameAtLevel σ p m) : σ m = m := h_tame.1

lemma IsTameAtLevel.exists_dvd_sum_sub_one (h_tame : IsTameAtLevel σ p m) :
    ∃ e : R, m ∣ ∑ i ∈ range p, (σ ^ i) e - 1 := h_tame.2.1

lemma IsTameAtLevel.pow_eq_one (h_tame : IsTameAtLevel σ p m) : σ ^ p = 1 := h_tame.2.2.1

lemma IsTameAtLevel.pos (h_tame : IsTameAtLevel σ p m) : 0 < p := h_tame.2.2.2.1

lemma IsTameAtLevel.mem_of_forall_sub_mem (h_tame : IsTameAtLevel σ p m) {i : ℕ}
    (hi : i ∈ Set.Ioo 0 p) (P : Ideal R) [P.IsPrime] (h_triv : ∀ y : R, (σ ^ i) y - y ∈ P) :
    m ∈ P := h_tame.2.2.2.2 i hi P h_triv

/-! ### Cyclic orbits -/

/-- A product over one period is invariant under the shift: reindex by the rotation of `Fin p`. -/
@[to_additive fixed_sum /-- A sum over one period is invariant under the shift. -/]
lemma map_prod_range_eq_self_of_periodic {M : Type*} [CommMonoid M] (τ : M →* M) (a : ℕ → M)
    (h_period : a p = a 0) (h_succ : ∀ i : ℕ, a (i + 1) = τ (a i)) :
    τ (∏ i ∈ range p, a i) = ∏ i ∈ range p, a i := by
  have h_shift : ∀ i : Fin p, a (finRotate p i : ℕ) = τ (a i) := by
    intro i
    cases p with
    | zero => exact i.elim0
    | succ k =>
      rw [← h_succ, coe_finRotate]
      split_ifs with h
      · rw [h, Fin.val_last, h_period]
      · rfl
  rw [← Fin.prod_univ_eq_prod_range a p, map_prod]
  simp only [← h_shift]
  exact Equiv.prod_comp (finRotate p) fun i ↦ a (i : ℕ)

/-- The `p`-step transfer of `y ↦ m * σ y` is multiplication by the norm of `m` after `σ ^ p`. -/
lemma iterate_mul_apply :
    ∀ x : R, (fun y : R ↦ m * σ y)^[p] x = (∏ i ∈ range p, (σ ^ i) m) * (σ ^ p) x := by
  intro x
  have h_norm : twistedNorm (σ : R →* R) p m = ∏ i ∈ range p, (σ ^ i) m := by
    simp only [RingHom.coe_pow]
    rfl
  rw [← h_norm, RingHom.coe_pow]
  exact iterate_mul_map (σ : R →* R) m p x

/-- The `i`-th iterate of a `σ`-semilinear map is `σ ^ i`-semilinear. -/
lemma iterate_map_smul_semilinear (τ : V →ₛₗ[σ] V) (i : ℕ) (a : R) (v : V) :
    τ^[i] (a • v) = (σ ^ i) a • τ^[i] v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, map_smulₛₗ, _root_.pow_succ', RingHom.mul_def]
    rfl

/-- The average of a vector over an orbit of period `p` is a fixed vector. -/
lemma apply_sum_range_iterate (τ : V →ₛₗ[σ] V) (v : V) (hv : τ^[p] v = v) :
    τ (∑ i ∈ range p, τ^[i] v) = ∑ i ∈ range p, τ^[i] v :=
  fixed_sum τ.toAddMonoidHom (fun i ↦ τ^[i] v) hv fun i ↦ iterate_succ_apply' τ i v

lemma isTameAtLevel_gal {K L : Type*} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K))
    [Finite Gal(L/K)] :
    IsTameAtLevel (R := L) σ (orderOf σ) 1 := by
  have h_coe (i : ℕ) (y : L) : ((σ : L →+* L) ^ i) y = (σ ^ i) y := by
    rw [RingHom.coe_pow, AlgEquiv.coe_pow]
    rfl
  refine ⟨map_one _, ⟨0, one_dvd _⟩, ?_, orderOf_pos σ, fun i hi P _ h_triv ↦ ?_⟩
  · refine RingHom.ext fun y ↦ ?_
    rw [h_coe, pow_orderOf_eq_one]
    rfl
  · -- `σ ^ i` moves some `y`, and the nonzero difference is a unit lying in `P`
    obtain ⟨y, hy⟩ : ∃ y, (σ ^ i) y ≠ y := by
      by_contra! h
      exact pow_ne_one_of_lt_orderOf hi.1.ne' hi.2 (AlgEquiv.ext h)
    have h_top : P = ⊤ := by
      refine P.eq_top_of_isUnit_mem (h_triv y) (IsUnit.mk0 _ (sub_ne_zero.2 ?_))
      rwa [h_coe]
    rw [h_top]
    exact Submodule.mem_top

lemma isTameAtLevel_one : IsTameAtLevel 1 1 m :=
  ⟨rfl, ⟨1, by simp⟩, one_pow 1, one_pos, fun i ⟨_, _⟩ ↦ by omega⟩

/-- Involutions with some `x - σ x` invertible are tame: `e = x (x - σ x)⁻¹` has trace one. -/
lemma IsTameAtLevel.of_sq_eq_one_of_isUnit_sub (hσ : σ ^ 2 = 1) (hx : IsUnit (x - σ x))
    (hm : σ m = m) :
    IsTameAtLevel σ 2 m := by
  have hσσ (y : R) : σ (σ y) = y := by
    have h := RingHom.congr_fun hσ y
    rwa [sq] at h
  obtain ⟨u, hu⟩ := hx
  have h_neg : Units.map (σ : R →* R) u = -u := Units.ext <| by
    change σ (u : R) = -(u : R)
    rw [hu, map_sub, hσσ, neg_sub]
  have h_inv : σ ((u⁻¹ : Rˣ) : R) = -((u⁻¹ : Rˣ) : R) := by
    have h := congrArg (fun w : Rˣ ↦ ((w⁻¹ : Rˣ) : R)) h_neg
    simpa using h
  have h_trace : ∑ i ∈ range 2, (σ ^ i) (x * ((u⁻¹ : Rˣ) : R)) = 1 := by
    rw [sum_range_succ, sum_range_one, pow_zero, pow_one]
    change x * ((u⁻¹ : Rˣ) : R) + σ (x * ((u⁻¹ : Rˣ) : R)) = 1
    rw [map_mul, h_inv, mul_neg, ← sub_eq_add_neg, ← sub_mul, ← hu, Units.mul_inv]
  refine ⟨hm, ⟨x * ((u⁻¹ : Rˣ) : R), by rw [h_trace, sub_self]; exact dvd_zero _⟩, hσ, two_pos,
    fun i hi P _ h_triv ↦ ?_⟩
  obtain rfl : i = 1 := by
    have h1 := hi.1
    have h2 := hi.2
    omega
  have h_mem : (u : R) ∈ P := by
    have h := P.neg_mem (h_triv x)
    rwa [pow_one, neg_sub, ← hu] at h
  rw [P.eq_top_of_isUnit_mem h_mem u.isUnit]
  exact Submodule.mem_top

lemma isFixedPt_prod_range_pow_apply (hσ : σ ^ p = 1) : IsFixedPt σ (∏ i ∈ range p, (σ ^ i) x) := by
  refine map_prod_range_eq_self_of_periodic (σ : R →* R) (fun i ↦ (σ ^ i) x) ?_ fun i ↦ ?_
  · change (σ ^ p) x = (σ ^ 0) x
    rw [hσ, pow_zero]
  · change (σ ^ (i + 1)) x = σ ((σ ^ i) x)
    rw [_root_.pow_succ']
    rfl

/-! ### Profinite rings -/

/-- Integral finite adeles: compactness gives the limit along the hyperfilter, and the ideals `M Ô`
are neighbourhoods of `0` with intersection `0`. -/
lemma isProfiniteRing_intAdeles {E : Type*} [Field E] [NumberField E] : IsProfiniteRing (Ô E) := by
  intro x
  have h_nhds (M : ℕ) (hM : M ≠ 0) : ∀ᶠ y : Ô E in nhds 0, (M : Ô E) ∣ y := by
    have h_open : (fun z : 𝔸f E ↦ (M : 𝔸f E) * z) '' (Ô E : Set (𝔸f E)) ∈ nhds 0 :=
      mem_nhds_zero_finAdele_iff.2 ⟨M, hM, fun z hz ↦ Set.mem_image_of_mem _ hz⟩
    have h_tendsto : Tendsto (Subtype.val : Ô E → 𝔸f E) (nhds 0) (nhds 0) :=
      continuous_subtype_val.tendsto' 0 0 rfl
    filter_upwards [h_tendsto h_open]
    rintro y ⟨z, hz, h⟩
    exact ⟨⟨z, hz⟩, Subtype.ext (by simpa using h.symm)⟩
  have : CompactSpace (Ô E) := isCompact_iff_compactSpace.mp isCompact_Ô
  obtain ⟨L, -, hL⟩ :=
    isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map x (hyperfilter ℕ)) (by simp)
  have h_lim : Tendsto x (hyperfilter ℕ) (nhds L) := hL
  have h_exists (M : ℕ) (hM : M ≠ 0) : ∀ᶠ N : ℕ in hyperfilter ℕ, (M : Ô E) ∣ x N - L :=
    (tendsto_sub_nhds_zero_iff.2 h_lim).eventually (h_nhds M hM)
  refine ⟨L, h_exists, fun L' hL' ↦ ?_⟩
  have h_dvd (M : ℕ) (hM : M ≠ 0) : (M : Ô E) ∣ L' - L := by
    obtain ⟨N, h1, h2⟩ := ((h_exists M hM).and (hL' M hM)).exists
    have h := dvd_sub h1 h2
    rwa [sub_sub_sub_cancel_left] at h
  by_contra h_ne
  have h_val : (0 : 𝔸f E) ≠ (L' - L).val := fun h ↦
    h_ne (sub_eq_zero.1 (Subtype.ext h.symm))
  obtain ⟨M, hM, h_small⟩ :=
    mem_nhds_zero_finAdele_iff.1 (isOpen_compl_singleton.mem_nhds h_val)
  obtain ⟨c, hc⟩ := h_dvd M hM
  exact h_small c.val c.2 (by rw [hc]; simp)

/-- Additive maps preserve divisibility by a natural number. -/
lemma natCast_dvd_map {A C : Type*} [Ring A] [Ring C] (f : A →+ C) (M : ℕ) {b : A}
    (h : (M : A) ∣ b) : (M : C) ∣ f b := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨f c, by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩

lemma IsProfiniteRing.of_retract (hR : IsProfiniteRing R) (i : B →+ R) (r : R →+ B)
    (hri : ∀ x : B, r (i x) = x) : IsProfiniteRing B := by
  intro x
  obtain ⟨L, hL, h_unique⟩ := hR fun N ↦ i (x N)
  refine ⟨r L, fun M hM ↦ (hL M hM).mono fun N h ↦ ?_, fun y hy ↦ ?_⟩
  · simpa [map_sub, hri] using natCast_dvd_map r M h
  · rw [← h_unique (i y) fun M hM ↦ (hy M hM).mono fun N h ↦ by
      simpa using natCast_dvd_map i M h, hri]

omit [DecidableEq n] in
/-- A ring whose additive group has `R`-coordinates is profinite: take limits coordinatewise. -/
lemma IsProfiniteRing.of_addEquiv_pi (hR : IsProfiniteRing R) (coords : B ≃+ (n → R)) :
    IsProfiniteRing B := by
  intro x
  choose L hL h_unique using fun k : n ↦ hR fun N ↦ coords (x N) k
  refine ⟨coords.symm L, fun M hM ↦ ?_, fun y hy ↦ coords.injective ?_⟩
  · filter_upwards [eventually_all.2 fun k ↦ hL k M hM] with N hN
    choose c hc using hN
    refine ⟨coords.symm c, coords.injective ?_⟩
    rw [← nsmul_eq_mul, map_nsmul, map_sub, coords.apply_symm_apply, coords.apply_symm_apply]
    funext k
    rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
    exact hc k
  · rw [coords.apply_symm_apply]
    funext k
    refine h_unique k _ fun M hM ↦ (hy M hM).mono fun N h ↦ ?_
    simpa using
      natCast_dvd_map ((Pi.evalAddMonoidHom (fun _ : n ↦ R) k).comp coords.toAddMonoidHom) M h

/-- The fixed ring is a retract of `R` through the average `x ↦ ∑ i, σ^i (e x)`, `tr e = 1`. -/
lemma IsProfiniteRing.eqLocus (hR : IsProfiniteRing R) (h_tame : IsTameAtLevel σ p 0) :
    IsProfiniteRing (σ.eqLocus 1) := by
  obtain ⟨e, he⟩ := h_tame.exists_dvd_sum_sub_one
  have h_trace : ∑ i ∈ range p, (σ ^ i) e = 1 := by rwa [zero_dvd_iff, sub_eq_zero] at he
  let T : R →ₛₗ[σ] R := σ.toSemilinearMap
  have hT (i : ℕ) (y : R) : T^[i] y = (σ ^ i) y := by
    rw [RingHom.coe_pow]
    rfl
  have h_fix (y : R) : σ (∑ i ∈ range p, (σ ^ i) y) = ∑ i ∈ range p, (σ ^ i) y := by
    have h := apply_sum_range_iterate (p := p) T y (by rw [hT, h_tame.pow_eq_one]; rfl)
    simp only [hT] at h
    exact h
  let average : R →+ σ.eqLocus 1 :=
    { toFun y := ⟨∑ i ∈ range p, (σ ^ i) (e * y), h_fix _⟩
      map_zero' := Subtype.ext (by simp)
      map_add' y z := Subtype.ext (by simp [mul_add, sum_add_distrib]) }
  refine hR.of_retract (σ.eqLocus 1).subtype.toAddMonoidHom average fun y ↦ Subtype.ext ?_
  change ∑ i ∈ range p, (σ ^ i) (e * (y : R)) = y
  have hy (i : ℕ) : (σ ^ i) (y : R) = y := by
    rw [RingHom.coe_pow]
    exact iterate_fixed y.2 i
  simp only [map_mul, hy, ← sum_mul, h_trace, one_mul]

/-! ### The limit homomorphism of a profinite ring -/

/-- The limit of a sequence is a ring homomorphism `(ℕ → R) → R` which fixes constants, only sees
residues modulo `N !`, and commutes with every ring endomorphism. -/
lemma IsProfiniteRing.exists_limit (hR : IsProfiniteRing R) :
    ∃ ℓ : (ℕ → R) →+* R, (∀ a : R, ℓ (fun _ ↦ a) = a) ∧
      (∀ x y : ℕ → R, (∀ᶠ N : ℕ in hyperfilter ℕ, ((N ! : ℕ) : R) ∣ x N - y N) → ℓ x = ℓ y) ∧
      ∀ (τ : R →+* R) (x : ℕ → R), ℓ (fun N ↦ τ (x N)) = τ (ℓ x) := by
  choose L hL h_unique using hR
  have h_const (a : R) : L (fun _ ↦ a) = a :=
    (h_unique _ a fun M _ ↦ .of_forall fun N ↦ by simp).symm
  have h_add (x y : ℕ → R) : L (x + y) = L x + L y := by
    refine (h_unique _ _ fun M hM ↦ ?_).symm
    filter_upwards [hL x M hM, hL y M hM] with N hx hy
    rw [Pi.add_apply, add_sub_add_comm]
    exact dvd_add hx hy
  have h_mul (x y : ℕ → R) : L (x * y) = L x * L y := by
    refine (h_unique _ _ fun M hM ↦ ?_).symm
    filter_upwards [hL x M hM, hL y M hM] with N hx hy
    rw [Pi.mul_apply,
      show x N * y N - L x * L y = (x N - L x) * y N + L x * (y N - L y) by ring]
    exact dvd_add (hx.mul_right _) (hy.mul_left _)
  let ℓ : (ℕ → R) →+* R :=
    { toFun := L, map_one' := h_const 1, map_mul' := h_mul, map_zero' := h_const 0,
      map_add' := h_add }
  refine ⟨ℓ, h_const, fun x y h ↦ ?_, fun τ x ↦ ?_⟩
  · refine h_unique y (L x) fun M hM ↦ ?_
    filter_upwards [hL x M hM, h, Nat.hyperfilter_le_atTop (eventually_ge_atTop M)] with
      N hx hxy hN
    have h_dvd : (M : R) ∣ x N - y N :=
      (Nat.cast_dvd_cast (Nat.dvd_factorial (Nat.pos_of_ne_zero hM) hN)).trans hxy
    have h' := dvd_sub hx h_dvd
    rwa [sub_sub_sub_cancel_left] at h'
  · refine (h_unique (fun N ↦ τ (x N)) (τ (L x)) fun M hM ↦ (hL x M hM).mono fun N h ↦ ?_).symm
    simpa using map_dvd τ h

/-! ### Passing to finite quotients -/

lemma IsTameAtLevel.of_semiconj (h_tame : IsTameAtLevel σ p m) (f : R →+* B) (hf : Semiconj f σ θ)
    (hθ : θ ^ p = 1) : IsTameAtLevel θ p (f m) := by
  have h_pow (i : ℕ) (y : R) : (θ ^ i) (f y) = f ((σ ^ i) y) := by
    rw [RingHom.coe_pow, RingHom.coe_pow]
    exact (hf.iterate_right i y).symm
  obtain ⟨e, w, hw⟩ := h_tame.exists_dvd_sum_sub_one
  refine ⟨by rw [← hf m, h_tame.apply_eq_self], ⟨f e, f w, ?_⟩, hθ, h_tame.pos,
    fun i hi P _ h_triv ↦ ?_⟩
  · simp only [h_pow]
    rw [← map_sum, ← map_one f, ← map_sub, hw, map_mul]
  · refine h_tame.mem_of_forall_sub_mem hi (P.comap f) fun y ↦ ?_
    rw [Ideal.mem_comap, map_sub, ← h_pow]
    exact h_triv (f y)

lemma span_natCast_le_comap (σ : R →+* R) (N : ℕ) : span {(N : R)} ≤ (span {(N : R)}).comap σ := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  change σ N ∈ span {(N : R)}
  rw [map_natCast]
  exact mem_span_singleton_self _

/-- The ring endomorphism of `R ⧸ (N)` induced by `σ`, for a natural number `N`. -/
def quotientNatMap (σ : R →+* R) (N : ℕ) : R ⧸ span {(N : R)} →+* R ⧸ span {(N : R)} :=
  quotientMap (span {(N : R)}) σ (span_natCast_le_comap σ N)

private lemma quotientNatMap_pow_mk (σ : R →+* R) (N i : ℕ) (y : R) :
    (quotientNatMap σ N ^ i) (mk (span {(N : R)}) y) = mk (span {(N : R)}) ((σ ^ i) y) := by
  have h : Semiconj (mk (span {(N : R)})) σ (quotientNatMap σ N) := fun _ ↦ rfl
  rw [RingHom.coe_pow, RingHom.coe_pow]
  exact (h.iterate_right i y).symm

lemma IsProfiniteRing.exists_algHom_semiconj (hR : IsProfiniteRing R) (σ : R →+* R) :
    ∃ Λ : (∀ N : ℕ, R ⧸ span {((N ! : ℕ) : R)}) →ₐ[R] R,
      Semiconj Λ (Pi.map fun N : ℕ ↦ quotientNatMap σ N !) σ := by
  obtain ⟨ℓ, h_const, h_eq, h_comm⟩ := hR.exists_limit
  choose s hs using fun (z : ∀ N : ℕ, R ⧸ span {((N ! : ℕ) : R)}) (N : ℕ) ↦
    Ideal.Quotient.mk_surjective (z N)
  -- the limit of any lift of the residues is the limit of the chosen lift
  have key (z : ∀ N : ℕ, R ⧸ span {((N ! : ℕ) : R)}) (y : ℕ → R)
      (h : ∀ N : ℕ, mk (span {((N ! : ℕ) : R)}) (y N) = z N) : ℓ (s z) = ℓ y :=
    h_eq _ _ <| .of_forall fun N ↦
      Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (by rw [hs, h]))
  refine ⟨{ toFun z := ℓ (s z)
            map_one' := (key 1 1 fun N ↦ map_one _).trans (map_one ℓ)
            map_mul' z w := (key (z * w) (s z * s w) fun N ↦ by
              rw [Pi.mul_apply, map_mul, hs, hs, Pi.mul_apply]).trans (map_mul ℓ _ _)
            map_zero' := (key 0 0 fun N ↦ map_zero _).trans (map_zero ℓ)
            map_add' z w := (key (z + w) (s z + s w) fun N ↦ by
              rw [Pi.add_apply, map_add, hs, hs, Pi.add_apply]).trans (map_add ℓ _ _)
            commutes' a := (key _ (fun _ ↦ a) fun N ↦ rfl).trans (h_const a) }, fun z ↦ ?_⟩
  change ℓ (s (Pi.map (fun N ↦ quotientNatMap σ N !) z)) = σ (ℓ (s z))
  rw [← h_comm]
  refine key _ _ fun N ↦ ?_
  rw [Pi.map_apply, ← hs z N]
  rfl

lemma IsProfiniteRing.finite_quotient_natCast (hR : IsProfiniteRing R) {N : ℕ} (hN : N ≠ 0) :
    Finite (R ⧸ span {(N : R)}) := by
  refine .of_not_infinite fun h_inf ↦ ?_
  let f : ℕ ↪ R ⧸ span {(N : R)} := h_inf.natEmbedding _
  choose y hy using fun k : ℕ ↦ Ideal.Quotient.mk_surjective (f k)
  obtain ⟨L, hL, -⟩ := hR y
  have h_const : ∀ᶠ k : ℕ in hyperfilter ℕ, f k = mk (span {(N : R)}) L :=
    (hL N hN).mono fun k h ↦ by
      rw [← hy k]
      exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)
  have h_sub : {k | f k = mk (span {(N : R)}) L}.Subsingleton :=
    fun a ha b hb ↦ f.injective (ha.trans hb.symm)
  exact h_sub.finite.notMem_hyperfilter h_const

lemma isTameAtLevel_quotientNatMap (h_tame : IsTameAtLevel σ p m) (N : ℕ) :
    IsTameAtLevel (quotientNatMap σ N) p (mk (span {(N : R)}) m) := by
  refine h_tame.of_semiconj _ (fun _ ↦ rfl) (RingHom.ext fun z ↦ ?_)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [quotientNatMap_pow_mk, h_tame.pow_eq_one]
  rfl

lemma IsTameAtLevel.exists_algHom_semiconj_quotientNatMap (h_tame : IsTameAtLevel σ p m)
    (hR : IsProfiniteRing R) :
    ∃ Λ : (∀ N : ℕ, R ⧸ span {((N ! : ℕ) : R)}) →ₐ[R] R,
      Semiconj Λ (Pi.map fun N : ℕ ↦ quotientNatMap σ N !) σ ∧
      ∀ N : ℕ, Finite (R ⧸ span {((N ! : ℕ) : R)}) ∧
        IsTameAtLevel (quotientNatMap σ N !) p (mk (span {((N ! : ℕ) : R)}) m) := by
  obtain ⟨Λ, hΛ⟩ := hR.exists_algHom_semiconj σ
  exact ⟨Λ, hΛ, fun N ↦ ⟨hR.finite_quotient_natCast (factorial_ne_zero N),
    isTameAtLevel_quotientNatMap h_tame _⟩⟩

/-! ### Dual coordinates modulo a prime, and fixed vectors -/

/-- A spanning set of a finite dimensional space contains an independent family of full size. -/
lemma exists_linearIndependent_of_span_eq_top {K W ι : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] [Fintype ι] {s : Set W} (hs : Submodule.span K s = ⊤)
    (hι : Fintype.card ι = Module.finrank K W) :
    ∃ f : ι → W, (∀ i, f i ∈ s) ∧ LinearIndependent K f := by
  obtain ⟨f, hf_mem, -, hf⟩ := Submodule.exists_fun_fin_finrank_span_eq K s
  have h_rank : Module.finrank K (Submodule.span K s) = Fintype.card ι := by
    rw [hs, finrank_top, hι]
  let e : ι ≃ Fin (Module.finrank K (Submodule.span K s)) :=
    Fintype.equivFinOfCardEq h_rank.symm
  exact ⟨f ∘ e, fun i ↦ hf_mem _, hf.comp e e.injective⟩

/-- Dedekind independence of `σ^0, …, σ^(p-1)` modulo a prime `P ∌ m`: there are `a j`, `b j` and
`r ∉ P` with `∑ j, b j σ^i (a j) = r` for `i = 0` and `0` for `0 < i < p`. -/
lemma IsTameAtLevel.exists_sum_mul_pow_apply (h_tame : IsTameAtLevel σ p m) (P : Ideal R)
    [P.IsPrime] (hm : m ∉ P) :
    ∃ r ∉ P, ∃ a b : Fin p → R,
      ∀ i : Fin p, ∑ j, b j * (σ ^ (i : ℕ)) (a j) = if (i : ℕ) = 0 then r else 0 := by
  let K := FractionRing (R ⧸ P)
  let ι : R →+* K := (algebraMap (R ⧸ P) K).comp (mk P)
  have hι (y : R) : ι y = 0 ↔ y ∈ P := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  let χ : Fin p → (R →* K) := fun i ↦ (ι.comp (σ ^ (i : ℕ))).toMonoidHom
  have h_ne (i j : Fin p) (hij : (i : ℕ) < j) : χ i ≠ χ j := by
    intro h
    have h_add (k l : ℕ) (y : R) : (σ ^ k) ((σ ^ l) y) = (σ ^ (k + l)) y := by
      rw [pow_add]
      rfl
    have h_triv (y : R) : (σ ^ ((j : ℕ) - i)) y - y ∈ P := by
      have h_at : ι ((σ ^ (i : ℕ)) ((σ ^ (p - i)) y)) = ι ((σ ^ (j : ℕ)) ((σ ^ (p - i)) y)) :=
        DFunLike.congr_fun h ((σ ^ (p - i)) y)
      have hi : (i : ℕ) + (p - i) = p := by omega
      have hj : (j : ℕ) + (p - i) = (j - i) + p := by
        have := j.isLt
        omega
      rw [h_add, h_add, hi, hj, ← h_add ((j : ℕ) - i), h_tame.pow_eq_one] at h_at
      rw [← hι, map_sub, sub_eq_zero]
      exact h_at.symm
    have := j.isLt
    exact hm (h_tame.mem_of_forall_sub_mem (i := (j : ℕ) - i) ⟨by omega, by omega⟩ P h_triv)
  have h_inj : Injective χ := by
    intro i j h
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd h (h_ne i j hij)
    · exact Fin.ext hij
    · exact absurd h.symm (h_ne j i hij)
  have h_indep : LinearIndependent K (fun i : Fin p ↦ (χ i : R → K)) :=
    (linearIndependent_monoidHom R K).comp χ h_inj
  have h_span : Submodule.span K (Set.range (flip fun i : Fin p ↦ (χ i : R → K))) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.2 h_indep
  obtain ⟨f, hf_mem, hf⟩ :=
    exists_linearIndependent_of_span_eq_top (ι := Fin p) h_span (by simp)
  choose a ha using hf_mem
  let M : Matrix (Fin p) (Fin p) R := of fun i j ↦ (σ ^ (i : ℕ)) (a j)
  have h_col : (ι.mapMatrix M).col = f := funext fun j ↦ ha j
  have h_unit : IsUnit (ι.mapMatrix M) := linearIndependent_cols_iff_isUnit.1 (h_col ▸ hf)
  have h_det : M.det ∉ P := by
    rw [← hι, RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h_unit).ne_zero
  let z : Fin p := ⟨0, h_tame.pos⟩
  refine ⟨M.det, h_det, a, M.adjugate *ᵥ Pi.single z 1, fun i ↦ ?_⟩
  have h_mv : M *ᵥ (M.adjugate *ᵥ Pi.single z 1) = M.det • Pi.single z 1 := by
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  calc ∑ j, (M.adjugate *ᵥ Pi.single z 1) j * (σ ^ (i : ℕ)) (a j)
      = (M *ᵥ (M.adjugate *ᵥ Pi.single z 1)) i := sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = (M.det • (Pi.single z 1 : Fin p → R)) i := congrFun h_mv i
    _ = if (i : ℕ) = 0 then M.det else 0 := by
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases h : (i : ℕ) = 0
      · obtain rfl : i = z := Fin.ext h
        rw [Pi.single_eq_same, mul_one, if_pos h]
      · rw [Pi.single_eq_of_ne (fun h' : i = z ↦ h (congrArg Fin.val h')), mul_zero, if_neg h]

/-- With such dual coordinates, `r • v` is a combination of orbit averages. -/
lemma smul_eq_sum_average {r : R} {a b : Fin p → R} (hp : 0 < p)
    (hab : ∀ i : Fin p, ∑ j, b j * (σ ^ (i : ℕ)) (a j) = if (i : ℕ) = 0 then r else 0)
    (τ : V →ₛₗ[σ] V) (v : V) :
    r • v = ∑ j, b j • ∑ i ∈ range p, τ^[i] (a j • v) := by
  have h_inner (j : Fin p) :
      ∑ i ∈ range p, τ^[i] (a j • v) = ∑ i : Fin p, (σ ^ (i : ℕ)) (a j) • τ^[i] v := by
    rw [← Fin.sum_univ_eq_sum_range fun i ↦ τ^[i] (a j • v)]
    exact sum_congr rfl fun i _ ↦ iterate_map_smul_semilinear τ i (a j) v
  simp only [h_inner, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, hab]
  rw [sum_eq_single_of_mem (⟨0, hp⟩ : Fin p) (mem_univ _)]
  · simp
  · intro i _ hi
    rw [if_neg fun h ↦ hi (Fin.ext h), zero_smul]

/-- Galois descent at a prime: some `r ∉ P` multiplies `V` into the span of the fixed vectors. -/
lemma IsTameAtLevel.exists_smul_mem_span_fixedPoints (h_tame : IsTameAtLevel σ p m)
    (τ : V →ₛₗ[σ] V) (hτ : ∀ v : V, τ^[p] v = v) (P : Ideal R) [hP : IsPrime P] (hm : m ∉ P) :
    ∃ r ∉ P, ∀ v : V, r • v ∈ Submodule.span R (fixedPoints τ) := by
  obtain ⟨r, hr, a, b, hab⟩ := h_tame.exists_sum_mul_pow_apply P hm
  refine ⟨r, hr, fun v ↦ ?_⟩
  rw [smul_eq_sum_average h_tame.pos hab τ v]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (apply_sum_range_iterate τ (a j • v) (hτ _)))

/-! ### Gluing scalars -/

/-- A `σ`-fixed multiple of `m` lying in `J` and `≡ 1` modulo the stable ideal `I`: the norm of an
element provided by comaximality. -/
lemma IsTameAtLevel.exists_fixed_norm (h_tame : IsTameAtLevel σ p m) {I J : Ideal R}
    (hI : ∀ y ∈ I, σ y ∈ I) (h_top : span {m} * J ⊔ I = ⊤) :
    ∃ N : R, σ N = N ∧ m ∣ N ∧ N ∈ J ∧ N - 1 ∈ I := by
  obtain ⟨a, ha, t, ht, hat⟩ := Submodule.mem_sup.1 (h_top ▸ Submodule.mem_top :
    (1 : R) ∈ span {m} * J ⊔ I)
  have ha' := Ideal.mul_le_inf ha
  have h_dvd : a ∣ ∏ i ∈ range p, (σ ^ i) a :=
    dvd_prod_of_mem (fun i ↦ (σ ^ i) a) (mem_range.2 h_tame.pos)
  have h_stable (i : ℕ) : (σ ^ i) t ∈ I := by
    induction i with
    | zero => exact ht
    | succ i ih =>
      rw [_root_.pow_succ']
      exact hI _ ih
  refine ⟨∏ i ∈ range p, (σ ^ i) a, isFixedPt_prod_range_pow_apply h_tame.pow_eq_one,
    (Ideal.mem_span_singleton.1 ha'.1).trans h_dvd, J.mem_of_dvd h_dvd ha'.2, ?_⟩
  rw [← Ideal.Quotient.eq, map_one, map_prod]
  refine prod_eq_one fun i _ ↦ ?_
  rw [← map_one (mk I), Ideal.Quotient.eq, eq_sub_of_add_eq hat, map_sub, map_one,
    sub_sub_cancel_left]
  exact I.neg_mem (h_stable i)

lemma IsTameAtLevel.exists_fixed_separating (h_tame : IsTameAtLevel σ p m)
    (hart : IsArtinianRing R) {d : R} (hd : m ∣ 1 - d) {M : Ideal R}
    (hM : ∀ i : ℕ, (σ ^ i) d ∈ M) :
    ∃ N : R,
      σ N = N ∧
      m ∣ N ∧
      Ideal.Quotient.mk M N = 1 ∧
      ∀ P : Ideal R, P.IsPrime → d ∉ P → N ∈ P := by
  have := hart
  let I : Ideal R := span (Set.range fun i : ℕ ↦ (σ ^ i) d)
  have hI : I ≤ I.comap σ := Ideal.span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i + 1, by simp only [_root_.pow_succ']; rfl⟩
  have h_fin : {Q : Ideal R | Q.IsMaximal ∧ d ∉ Q}.Finite :=
    (IsArtinianRing.setOfPred_isMaximal_finite R).subset fun Q hQ ↦ hQ.1
  have h_top : span {m} * h_fin.toFinset.inf id ⊔ I = ⊤ := by
    by_contra h_ne
    obtain ⟨Q, hQ, h_le⟩ := Ideal.exists_le_maximal _ h_ne
    have hdQ : d ∈ Q := le_sup_right.trans h_le (Ideal.subset_span ⟨0, rfl⟩)
    rcases hQ.isPrime.mul_le.1 (le_sup_left.trans h_le) with h | h
    · have h1 : 1 - d ∈ Q := Q.mem_of_dvd hd (h (mem_span_singleton_self m))
      refine hQ.ne_top ((Ideal.eq_top_iff_one Q).2 ?_)
      simpa using Q.add_mem h1 hdQ
    · obtain ⟨Q', hQ', h_le'⟩ := hQ.isPrime.inf_le'.1 h
      rw [h_fin.mem_toFinset] at hQ'
      exact hQ'.2 (hQ'.1.eq_of_le hQ.ne_top h_le' ▸ hdQ)
  obtain ⟨N, hN, hNm, hNJ, hNI⟩ := h_tame.exists_fixed_norm (I := I) (fun y hy ↦ hI hy) h_top
  refine ⟨N, hN, hNm, ?_, fun P hP hdP ↦ ?_⟩
  · rw [← map_one (mk M), Ideal.Quotient.eq]
    refine (Ideal.span_le.2 ?_ : I ≤ M) hNI
    rintro _ ⟨i, rfl⟩
    exact hM i
  · have hP_max : P.IsMaximal := (IsArtinianRing.isPrime_iff_isMaximal P).1 hP
    exact (Finset.inf_le (f := id) (h_fin.mem_toFinset.2 ⟨hP_max, hdP⟩) :
      h_fin.toFinset.inf id ≤ P) hNJ

/-! ### Invertible fixed matrices -/

/-- Fixed vectors span modulo `P`, so `n` of them are the columns of a fixed matrix whose
determinant is outside `P`. -/
lemma IsTameAtLevel.exists_fixed_det_notMem (h_tame : IsTameAtLevel σ p m) {c : Matrix n n R}
    {τ : Matrix n n R →ₛₗ[σ] Matrix n n R}
    (hτ : ∀ v : Matrix n n R, τ v = c * v.map σ) (hτ_period : ∀ v : Matrix n n R, τ^[p] v = v)
    (P : Ideal R) [P.IsPrime] (hm : m ∉ P) : ∃ v : Matrix n n R, τ v = v ∧ v.det ∉ P := by
  obtain ⟨r, hr, a, b, hab⟩ := h_tame.exists_sum_mul_pow_apply P hm
  let K := FractionRing (R ⧸ P)
  let ι : R →+* K := (algebraMap (R ⧸ P) K).comp (mk P)
  have hι (y : R) : ι y = 0 ↔ y ∈ P := by
    rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem]
  have hr0 : ι r ≠ 0 := fun h ↦ hr ((hι r).1 h)
  let s : Set (n → K) := {w | ∃ G : Matrix n n R, τ G = G ∧ ∃ l : n, (fun i ↦ ι (G i l)) = w}
  have h_col (l : n) : (fun i ↦ ι ((r • (1 : Matrix n n R)) i l)) ∈ Submodule.span K s := by
    let A (j : Fin p) : Matrix n n R := ∑ i ∈ range p, τ^[i] (a j • 1)
    have h_sum : (fun i ↦ ι ((r • (1 : Matrix n n R)) i l)) =
        ∑ j, ι (b j) • fun i ↦ ι (A j i l) := by
      funext i
      rw [smul_eq_sum_average h_tame.pos hab τ 1]
      simp [A, Matrix.sum_apply, Finset.sum_apply]
    rw [h_sum]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨A j, apply_sum_range_iterate τ _ (hτ_period _), l, rfl⟩)
  have hs : Submodule.span K s = ⊤ := by
    rw [_root_.eq_top_iff, ← (Pi.basisFun K n).span_eq, Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    have h_basis : Pi.basisFun K n l = (ι r)⁻¹ • fun i ↦ ι ((r • (1 : Matrix n n R)) i l) := by
      funext i
      rw [Pi.basisFun_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul,
        ← mul_assoc, inv_mul_cancel₀ hr0, one_mul, Matrix.one_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [h_basis]
    exact Submodule.smul_mem _ _ (h_col l)
  obtain ⟨f, hf_mem, hf⟩ := exists_linearIndependent_of_span_eq_top (ι := n) hs (by simp)
  choose G hG l hl using hf_mem
  let H : Matrix n n R := of fun i k ↦ G k i (l k)
  refine ⟨H, ?_, fun h_mem ↦ ?_⟩
  · rw [hτ]
    ext i k
    have h := congrFun (congrFun ((hτ (G k)).symm.trans (hG k)) i) (l k)
    simpa [mul_apply, H] using h
  · have h_cols : (ι.mapMatrix H).col = f := funext fun k ↦ hl k
    have h_unit : IsUnit (ι.mapMatrix H) := linearIndependent_cols_iff_isUnit.1 (h_cols ▸ hf)
    refine ((Matrix.isUnit_iff_isUnit_det _).1 h_unit).ne_zero ?_
    rw [← RingHom.map_det]
    exact (hι _).2 h_mem

/-- `g ≡ 1 mod m` means that the image of `g` over `R ⧸ (m)` is `1`. -/
lemma exists_eq_one_add_smul_iff (m : R) (g : Matrix n n R) :
    (∃ W : Matrix n n R, g = 1 + m • W) ↔ (mk (span {m})).mapMatrix g = 1 := by
  constructor
  · rintro ⟨W, rfl⟩
    have h : (mk (span {m})).mapMatrix (m • W) = 0 := by
      ext i j
      simp [Ideal.Quotient.mk_singleton_self]
    rw [map_add, map_one, h, add_zero]
  · intro h
    have h_dvd (i j : n) : ∃ w, g i j - (1 : Matrix n n R) i j = m * w := by
      refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_)
      have h1 : mk (span {m}) (g i j) = (1 : Matrix n n (R ⧸ span {m})) i j :=
        congrFun (congrFun h i) j
      rw [h1, Matrix.one_apply, Matrix.one_apply, apply_ite (mk (span {m})), map_one, map_zero]
    choose W hW using h_dvd
    refine ⟨of W, ?_⟩
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul, ← hW]
    ring

/-- The average of `e • 1`, with `e` of trace one, is a fixed matrix `≡ 1 mod m`. -/
lemma IsTameAtLevel.exists_fixed_eq_one_add_smul (h_tame : IsTameAtLevel σ p m)
    {c Y : Matrix n n R} (hY : c = 1 + m • Y) {τ : Matrix n n R →ₛₗ[σ] Matrix n n R}
    (hτ : ∀ v : Matrix n n R, τ v = c * v.map σ) (hτ_period : ∀ v : Matrix n n R, τ^[p] v = v) :
    ∃ g : Matrix n n R, τ g = g ∧ ∃ W : Matrix n n R, g = 1 + m • W := by
  obtain ⟨e, he⟩ := h_tame.exists_dvd_sum_sub_one
  let π : R →+* R ⧸ span {m} := mk (span {m})
  have h_c : π.mapMatrix c = 1 := (exists_eq_one_add_smul_iff m c).1 ⟨Y, hY⟩
  have h_orbit (i : ℕ) : π.mapMatrix (τ^[i] 1) = 1 := by
    induction i with
    | zero => exact map_one _
    | succ i ih =>
      obtain ⟨Z, hZ⟩ := (exists_eq_one_add_smul_iff m _).2 ih
      have h_map : π.mapMatrix ((τ^[i] 1).map σ) = 1 := by
        refine (exists_eq_one_add_smul_iff m _).1 ⟨Z.map σ, ?_⟩
        change σ.mapMatrix (τ^[i] 1) = _
        rw [hZ, map_add, map_one]
        congr 1
        ext a b
        simp [h_tame.apply_eq_self]
      rw [iterate_succ_apply', hτ, map_mul, h_c, h_map, one_mul]
  have h_trace : π (∑ i ∈ range p, (σ ^ i) e) = 1 := by
    rw [← map_one π]
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 he)
  refine ⟨∑ i ∈ range p, τ^[i] (e • 1), apply_sum_range_iterate τ _ (hτ_period _),
    (exists_eq_one_add_smul_iff m _).2 ?_⟩
  have h_term (i : ℕ) : π.mapMatrix (τ^[i] (e • 1)) = π ((σ ^ i) e) • 1 := by
    have h_smul (a : R) (X : Matrix n n R) : π.mapMatrix (a • X) = π a • π.mapMatrix X := by
      ext k l
      simp
    rw [iterate_map_smul_semilinear, h_smul, h_orbit]
  change π.mapMatrix (∑ i ∈ range p, τ^[i] (e • 1)) = 1
  rw [map_sum]
  simp only [h_term]
  rw [← sum_smul, ← map_sum, h_trace, one_smul]

/-! ### Hilbert 90 for `GL n` -/

/-- Artinian case: the invertible fixed frames at the finitely many maximal ideals are glued, one
ideal at a time, with fixed scalars. -/
lemma IsTameAtLevel.hilbert90_gl_of_isArtinianRing (h_tame : IsTameAtLevel σ p m)
    (hart : IsArtinianRing R) (c : GL n R) {Y : Matrix n n R} (hY : c.val = 1 + m • Y)
    (hc : twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R, c * k.val.map σ = k ∧ k.val = 1 + m • W := by
  have := hart
  let f : Matrix n n R →* Matrix n n R := (σ.mapMatrix : Matrix n n R →+* Matrix n n R)
  let τ : Matrix n n R →ₛₗ[σ] Matrix n n R :=
    { toFun v := c.val * v.map σ
      map_add' v w := by rw [Matrix.map_add σ (map_add σ), mul_add]
      map_smul' a v := by
        ext i j
        simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm] }
  have hτ (v : Matrix n n R) : τ v = c.val * v.map σ := rfl
  have h_norm : twistedNorm f p c.val = 1 := by
    have h := map_twistedNorm (σ := f) (τ := GeneralLinearGroup.map σ)
      (Units.coeHom (Matrix n n R)) (fun _ ↦ rfl) p c
    rw [hc, map_one] at h
    exact h.symm
  have h_per (v : Matrix n n R) : τ^[p] v = v := by
    have h_map : f^[p] v = v := by
      ext i j
      have h : (f^[p] v) i j = σ^[p] (v i j) :=
        Function.Semiconj.iterate_right (f := fun X : Matrix n n R ↦ X i j) (ga := f) (gb := σ)
          (fun _ ↦ rfl) p v
      rw [h, ← RingHom.coe_pow, h_tame.pow_eq_one]
      rfl
    change (fun X ↦ c.val * f X)^[p] v = v
    rw [iterate_mul_map, h_norm, one_mul, h_map]
  have h_det_c : IsUnit c.val.det := (Matrix.isUnit_iff_isUnit_det _).1 c.isUnit
  obtain ⟨g₀, hg₀, hg₀_lev⟩ := h_tame.exists_fixed_eq_one_add_smul hY hτ h_per
  rw [exists_eq_one_add_smul_iff] at hg₀_lev
  let π : R →+* R ⧸ span {m} := mk (span {m})
  have h_det_congr (A : Ideal R) (X Z : Matrix n n R)
      (h : (mk A).mapMatrix X = (mk A).mapMatrix Z) : X.det ∈ A ↔ Z.det ∈ A := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det,
      RingHom.map_det, h]
  have h_surj (i : ℕ) : Surjective (σ ^ i) := by
    have h1 : Surjective σ := fun y ↦ ⟨(σ ^ (p - 1)) y, by
      change (σ * σ ^ (p - 1)) y = y
      rw [← _root_.pow_succ', Nat.sub_add_cancel h_tame.pos, h_tame.pow_eq_one]
      rfl⟩
    rw [RingHom.coe_pow]
    exact h1.iterate i
  have h_glue : ∀ S : Finset (Ideal R), (∀ M ∈ S, M.IsMaximal) →
      ∃ g : Matrix n n R, τ g = g ∧ π.mapMatrix g = 1 ∧ ∀ M ∈ S, g.det ∉ M := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨g₀, hg₀, hg₀_lev, by simp⟩
    | insert M₀ S _ ih =>
      intro h_max
      have hM₀ := h_max M₀ (mem_insert_self _ _)
      have := hM₀.isPrime
      obtain ⟨g, hg, hg_lev, hg_S⟩ := ih fun M hM ↦ h_max M (mem_insert_of_mem hM)
      by_cases hg_M₀ : g.det ∈ M₀
      swap
      · exact ⟨g, hg, hg_lev, (Finset.forall_mem_insert _ _ _).2 ⟨hg_M₀, hg_S⟩⟩
      have hm_M₀ : m ∉ M₀ := fun hm ↦ by
        have h1 : g.det - 1 ∈ span {m} := by
          rw [← Ideal.Quotient.eq, map_one, RingHom.map_det, hg_lev, det_one]
        have h2 : g.det - 1 ∈ M₀ := (Ideal.span_le.2 (Set.singleton_subset_iff.2 hm) :
          span {m} ≤ M₀) h1
        exact hM₀.ne_top ((Ideal.eq_top_iff_one M₀).2 (by simpa using M₀.sub_mem hg_M₀ h2))
      obtain ⟨v, hv, hv_M₀⟩ := h_tame.exists_fixed_det_notMem hτ h_per M₀ hm_M₀
      -- the determinant of a fixed matrix lies in `M₀` together with all its conjugates
      have h_conj (i : ℕ) : (σ ^ i) v.det ∈ M₀ ↔ v.det ∈ M₀ := by
        have h_det : v.det = c.val.det * σ v.det := by
          conv_lhs => rw [← hv, hτ, det_mul]
          rw [RingHom.map_det]
          rfl
        induction i with
        | zero => rfl
        | succ i ih_i =>
          have h_step : (σ ^ i) v.det = (σ ^ i) c.val.det * (σ ^ (i + 1)) v.det := by
            conv_lhs => rw [h_det]
            rw [map_mul, pow_succ]
            rfl
          have h1 : (σ ^ i) v.det ∈ M₀ ↔ (σ ^ (i + 1)) v.det ∈ M₀ := by
            rw [h_step]
            exact M₀.unit_mul_mem_iff_mem (h_det_c.map _)
          exact h1.symm.trans ih_i
      let Q (i : ℕ) : Ideal R := M₀.comap (σ ^ i)
      have hQ_mod (i : ℕ) : Q i = Q (i % p) := by
        simp only [Q]
        rw [← pow_eq_pow_mod i h_tame.pow_eq_one]
      have hm_Q (i : ℕ) : m ∉ Q i := fun h ↦ by
        have h' : (σ ^ i) m ∈ M₀ := h
        rw [RingHom.coe_pow, iterate_fixed h_tame.apply_eq_self] at h'
        exact hm_M₀ h'
      let I : Ideal R := (range p).inf Q
      let J : Ideal R := (S.filter fun M ↦ ∀ i, M ≠ Q i).inf id
      have hI (y : R) (hy : y ∈ I) : σ y ∈ I := by
        rw [Submodule.mem_finsetInf] at hy ⊢
        intro i hi
        have h_next : (i + 1) % p < p := Nat.mod_lt _ h_tame.pos
        have h : y ∈ Q (i + 1) := hQ_mod (i + 1) ▸ hy _ (mem_range.2 h_next)
        change (σ ^ i) (σ y) ∈ M₀
        have h' : (σ ^ (i + 1)) y ∈ M₀ := h
        rwa [pow_succ] at h'
      have h_top : span {m} * J ⊔ I = ⊤ := by
        by_contra h_ne
        obtain ⟨Q', hQ', h_le⟩ := Ideal.exists_le_maximal _ h_ne
        obtain ⟨i, -, hi⟩ := hQ'.isPrime.inf_le'.1 (le_sup_right.trans h_le)
        have := hM₀
        have hQi : (Q i).IsMaximal := Ideal.comap_isMaximal_of_surjective (σ ^ i) (h_surj i)
        have h_eq : Q i = Q' := hQi.eq_of_le hQ'.ne_top hi
        rcases hQ'.isPrime.mul_le.1 (le_sup_left.trans h_le) with h | h
        · exact hm_Q i (h_eq ▸ h (mem_span_singleton_self m))
        · obtain ⟨M, hM, h_le'⟩ := hQ'.isPrime.inf_le'.1 h
          rw [mem_filter] at hM
          exact hM.2 i (((h_max M (mem_insert_of_mem hM.1)).eq_of_le hQ'.ne_top h_le').trans
            h_eq.symm)
      obtain ⟨N, hN, hNm, hNJ, hNI⟩ := h_tame.exists_fixed_norm hI h_top
      refine ⟨g + N • (v - g), ?_, ?_, fun M hM ↦ ?_⟩
      · rw [map_add, map_smulₛₗ, map_sub, hg, hv, hN]
      · have h_zero : π.mapMatrix (N • (v - g)) = 0 := by
          ext i j
          exact Ideal.Quotient.eq_zero_iff_mem.2
            (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.2 hNm))
        rw [map_add, hg_lev, h_zero, add_zero]
      · by_cases h_orb : ∃ i, M = Q i
        · obtain ⟨i, rfl⟩ := h_orb
          have hN_one : mk (Q i) N = 1 := by
            rw [← map_one (mk (Q i)), Ideal.Quotient.eq, hQ_mod]
            exact (Finset.inf_le (f := Q) (mem_range.2 (Nat.mod_lt _ h_tame.pos)) :
              I ≤ Q (i % p)) hNI
          rw [h_det_congr (Q i) _ v (by
            ext a b
            change mk (Q i) (g a b + N * (v a b - g a b)) = mk (Q i) (v a b)
            rw [map_add, map_mul, hN_one, one_mul, map_sub, add_sub_cancel])]
          exact fun h ↦ hv_M₀ ((h_conj i).1 h)
        · have hM_S : M ∈ S := by
            refine (mem_insert.1 hM).resolve_left fun h ↦ h_orb ⟨0, ?_⟩
            rw [h]
            exact Ideal.ext fun _ ↦ Iff.rfl
          have hN_zero : mk M N = 0 := Ideal.Quotient.eq_zero_iff_mem.2
            ((Finset.inf_le (f := id) (mem_filter.2 ⟨hM_S, fun i h ↦ h_orb ⟨i, h⟩⟩) :
              J ≤ M) hNJ)
          rw [h_det_congr M _ g (by
            ext a b
            change mk M (g a b + N * (v a b - g a b)) = mk M (g a b)
            rw [map_add, map_mul, hN_zero, zero_mul, add_zero])]
          exact hg_S M hM_S
  have h_fin := IsArtinianRing.setOfPred_isMaximal_finite R
  obtain ⟨g, hg, hg_lev, hg_max⟩ :=
    h_glue h_fin.toFinset fun M hM ↦ h_fin.mem_toFinset.1 hM
  have h_unit : IsUnit g.det := by
    by_contra h
    obtain ⟨M, hM, h_le⟩ := Ideal.exists_le_maximal (span {g.det})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    exact hg_max M (h_fin.mem_toFinset.2 hM) (h_le (mem_span_singleton_self _))
  obtain ⟨W, hW⟩ := (exists_eq_one_add_smul_iff m g).2 hg_lev
  exact ⟨.mk'' g h_unit, W, hg, hW⟩

/-- Hilbert 90 for `GL n` at level `m`, over an Artinian or profinite ring. -/
lemma IsTameAtLevel.hilbert90_gl (h_tame : IsTameAtLevel σ p m)
    (hR : IsArtinianRing R ∨ IsProfiniteRing R) (c : GL n R) {Y : Matrix n n R}
    (hY : c.val = 1 + m • Y) (hc : twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R, c * k.val.map σ = k ∧ k.val = 1 + m • W := by
  rcases hR with hart | hR
  · exact h_tame.hilbert90_gl_of_isArtinianRing hart c hY hc
  obtain ⟨ℓ, h_const, h_eq, h_comm⟩ := hR.exists_limit
  let I (N : ℕ) : Ideal R := span {((N ! : ℕ) : R)}
  -- solutions modulo `N !`, lifted to `R`
  have h_sol (N : ℕ) : ∃ g h W : Matrix n n R,
      (mk (I N)).mapMatrix (c.val * g.map σ) = (mk (I N)).mapMatrix g ∧
      (mk (I N)).mapMatrix (g * h) = 1 ∧
      (mk (I N)).mapMatrix g = (mk (I N)).mapMatrix (1 + m • W) := by
    have : Finite (R ⧸ I N) := hR.finite_quotient_natCast (factorial_ne_zero N)
    let π : R →+* R ⧸ I N := mk (I N)
    let q : R ⧸ I N →+* R ⧸ I N := quotientNatMap σ N !
    have h_tame_q : IsTameAtLevel q p (π m) := isTameAtLevel_quotientNatMap h_tame _
    have h_lift (A : Matrix n n (R ⧸ I N)) : ∃ X : Matrix n n R, π.mapMatrix X = A := by
      choose X hX using fun i j ↦ Ideal.Quotient.mk_surjective (A i j)
      exact ⟨of X, Matrix.ext hX⟩
    have hY_q : (GeneralLinearGroup.map π c).val = 1 + π m • Y.map π := by
      change π.mapMatrix c.val = _
      rw [hY, map_add, map_one]
      congr 1
    have h_semi (δ : GL n R) : GeneralLinearGroup.map π (GeneralLinearGroup.map σ δ) =
        GeneralLinearGroup.map q (GeneralLinearGroup.map π δ) :=
      GeneralLinearGroup.ext fun _ _ ↦ rfl
    have hc_q : twistedNorm (GeneralLinearGroup.map q) p (GeneralLinearGroup.map π c) = 1 := by
      rw [← map_twistedNorm _ h_semi, hc, map_one]
    obtain ⟨k, W, hk, hW⟩ := h_tame_q.hilbert90_gl_of_isArtinianRing inferInstance _ hY_q hc_q
    obtain ⟨g, hg⟩ := h_lift k.val
    obtain ⟨h, hh⟩ := h_lift (k⁻¹).val
    obtain ⟨W', hW'⟩ := h_lift W
    refine ⟨g, h, W', ?_, ?_, ?_⟩
    · have h_map : π.mapMatrix (g.map σ) = (π.mapMatrix g).map q := by
        ext i j
        rfl
      rw [map_mul, h_map, hg]
      exact hk
    · rw [map_mul, hg, hh]
      exact k.mul_inv
    · have h_smul : π.mapMatrix (m • W') = π m • π.mapMatrix W' := by
        ext i j
        simp
      rw [hg, map_add, map_one, h_smul, hW', hW]
  choose g h W h_fix h_inv h_lev using h_sol
  -- entrywise limits
  let L (A : ℕ → Matrix n n R) : Matrix n n R := ℓ.mapMatrix (of fun i j N ↦ A N i j)
  have hL_eq (A A' : ℕ → Matrix n n R)
      (hA : ∀ N, (mk (I N)).mapMatrix (A N) = (mk (I N)).mapMatrix (A' N)) : L A = L A' := by
    ext i j
    exact h_eq _ _ <| .of_forall fun N ↦
      Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrFun (congrFun (hA N) i) j))
  have hL_mul (A A' : ℕ → Matrix n n R) : L (fun N ↦ A N * A' N) = L A * L A' := by
    simp only [L]
    rw [← map_mul]
    congr 1
    ext i j N
    simp [Matrix.mul_apply, Finset.sum_apply]
  have hL_const (X : Matrix n n R) : L (fun _ ↦ X) = X := by
    ext i j
    exact h_const (X i j)
  have hL_map (A : ℕ → Matrix n n R) : L (fun N ↦ (A N).map σ) = (L A).map σ := by
    ext i j
    exact h_comm σ fun N ↦ A N i j
  have h_one : L g * L h = 1 := by
    rw [← hL_mul]
    exact (hL_eq _ (fun _ ↦ 1) fun N ↦ by rw [h_inv, map_one]).trans (hL_const 1)
  refine ⟨⟨L g, L h, h_one, mul_eq_one_comm.1 h_one⟩, L W, ?_, ?_⟩
  · change c.val * (L g).map σ = L g
    calc c.val * (L g).map σ = L (fun N ↦ c.val * (g N).map σ) := by
          rw [hL_mul, hL_const, hL_map]
      _ = L g := hL_eq _ _ h_fix
  · change L g = 1 + m • L W
    rw [hL_eq _ _ h_lev]
    ext i j
    have h_split : (fun N ↦ (1 + m • W N) i j) =
        (fun _ ↦ (1 : Matrix n n R) i j) + (fun _ ↦ m) * fun N ↦ W N i j := rfl
    change ℓ (fun N ↦ (1 + m • W N) i j) = (1 : Matrix n n R) i j + m * ℓ (fun N ↦ W N i j)
    rw [h_split, map_add, map_mul, h_const, h_const]

/-! ### Units and norms -/

/-- Hilbert 90 for units at level `m`: the case of `1 × 1` matrices. -/
lemma IsTameAtLevel.hilbert90_unit (h_tame : IsTameAtLevel σ p m)
    (hR : IsArtinianRing R ∨ IsProfiniteRing R) (hx : IsUnit x) (hx_one : m ∣ x - 1)
    (hx_norm : ∏ i ∈ range p, (σ ^ i) x = 1) :
    ∃ g : Rˣ, m ∣ g - 1 ∧ x * σ g = g := by
  obtain ⟨y, hy⟩ := hx_one
  let c : GL Unit R := diagGL fun _ : Unit ↦ hx.unit
  have hc_val : c.val = 1 + m • of fun _ _ : Unit ↦ y := by
    ext i j
    obtain rfl : i = j := Subsingleton.elim i j
    simp [c]
    linear_combination hy
  have hc_norm : twistedNorm (GeneralLinearGroup.map σ) p c = 1 := by
    refine Units.ext ?_
    rw [twistedNorm_diagGL]
    have hx' : ∏ i ∈ range p, (⇑σ)^[i] x = 1 := by simpa [RingHom.coe_pow] using hx_norm
    simp [hx']
  obtain ⟨k, W, hk, hW⟩ := h_tame.hilbert90_gl hR c hc_val hc_norm
  have h_det : ((GeneralLinearGroup.det k : Rˣ) : R) = k.val () () := det_unique k.val
  refine ⟨GeneralLinearGroup.det k, ⟨W () (), ?_⟩, ?_⟩
  · rw [h_det, hW]
    simp
  · have h := congrFun (congrFun hk ()) ()
    rw [h_det]
    simpa [c, Matrix.mul_apply] using h

/-- Finite case of the norm theorem: by Hilbert 90 the kernel of the norm lies in the image of
`z ↦ z / σ z`, and counting shows that every fixed element of `1 + m R` is a norm. -/
lemma IsTameAtLevel.exists_norm_of_finite (h_tame : IsTameAtLevel σ p m) [Finite R] (hx : IsUnit x)
    (hσx : σ x = x) (hx_one : m ∣ x - 1) :
    ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x := by
  let H : Subgroup Rˣ := (Units.map (mk (span {m}) : R →* R ⧸ span {m})).ker
  have h_mem (u : Rˣ) : u ∈ H ↔ m ∣ (u : R) - 1 := by
    rw [MonoidHom.mem_ker, Units.ext_iff, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq,
      map_one]
    rfl
  have h_stable (i : ℕ) (u : H) : Units.map ((σ ^ i : R →+* R) : R →* R) u.1 ∈ H := by
    refine (h_mem _).2 ?_
    have h := map_dvd (σ ^ i) ((h_mem _).1 u.2)
    rw [map_sub, map_one, RingHom.coe_pow, iterate_fixed h_tame.apply_eq_self] at h
    change m ∣ (σ ^ i) (u.1 : R) - 1
    rw [RingHom.coe_pow]
    exact h
  let s (i : ℕ) : H →* H := ((Units.map ((σ ^ i : R →+* R) : R →* R)).comp H.subtype).codRestrict
    H (h_stable i)
  let N : H →* H := ∏ i ∈ range p, s i
  let D : H →* H := MonoidHom.id H / s 1
  have h_N (z : H) : ((N z).1 : R) = ∏ i ∈ range p, (σ ^ i) (z.1 : R) := by
    simp only [N, MonoidHom.finset_prod_apply, SubmonoidClass.coe_finsetProd, Units.coe_prod]
    rfl
  have h_s (z : H) : ((s 1 z).1 : R) = σ (z.1 : R) := by
    change (σ ^ 1) (z.1 : R) = _
    rw [pow_one]
  have h_range : N.range ≤ D.ker := by
    rintro _ ⟨z, rfl⟩
    change N z / s 1 (N z) = 1
    refine div_eq_one.2 (Subtype.ext (Units.ext ?_))
    rw [h_s, h_N]
    exact (isFixedPt_prod_range_pow_apply h_tame.pow_eq_one).eq.symm
  have h_ker : N.ker ≤ D.range := by
    intro u hu
    have hu_norm : ∏ i ∈ range p, (σ ^ i) (u.1 : R) = 1 := by
      rw [← h_N, MonoidHom.mem_ker.1 hu]
      rfl
    obtain ⟨g, hg, hgu⟩ := h_tame.hilbert90_unit (.inl inferInstance) u.1.isUnit
      ((h_mem _).1 u.2) hu_norm
    refine ⟨⟨g, (h_mem g).2 hg⟩, ?_⟩
    change _ / s 1 _ = u
    refine div_eq_of_eq_mul'' (Subtype.ext (Units.ext ?_))
    change (g : R) = (u.1 : R) * ((s 1 ⟨g, (h_mem g).2 hg⟩).1 : R)
    rw [h_s]
    exact hgu.symm
  have h_eq : N.range = D.ker := by
    refine Subgroup.eq_of_le_of_card_ge h_range (Nat.le_of_mul_le_mul_right ?_
      (Nat.card_pos (α := D.range)))
    have hD := D.ker.card_mul_index
    have hN := N.ker.card_mul_index
    rw [Subgroup.index_ker] at hD hN
    rw [hD, ← hN, mul_comm (Nat.card N.range)]
    exact Nat.mul_le_mul_right _ (Subgroup.card_le_of_le h_ker)
  have hx_mem : hx.unit ∈ H := (h_mem _).2 hx_one
  have hx_D : (⟨hx.unit, hx_mem⟩ : H) ∈ D.ker := by
    change _ / s 1 _ = 1
    refine div_eq_one.2 (Subtype.ext (Units.ext ?_))
    rw [h_s]
    exact hσx.symm
  obtain ⟨z, hz⟩ : (⟨hx.unit, hx_mem⟩ : H) ∈ N.range := h_eq ▸ hx_D
  refine ⟨z.1, (h_mem _).1 z.2, (h_mem _).1 (z⁻¹).2, ?_⟩
  rw [← h_N, hz]
  rfl

/-- Norm theorem at level `m`, over a finite or profinite ring. -/
lemma IsTameAtLevel.exists_prod_range_pow_apply_eq (h_tame : IsTameAtLevel σ p m)
    (hR : Finite R ∨ IsProfiniteRing R) (hx : IsUnit x) (hσx : σ x = x) (hx_one : m ∣ x - 1) :
    ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x := by
  rcases hR with hfin | hR
  · exact h_tame.exists_norm_of_finite hx hσx hx_one
  obtain ⟨ℓ, h_const, h_eq, h_comm⟩ := hR.exists_limit
  let I (N : ℕ) : Ideal R := span {((N ! : ℕ) : R)}
  have h_sol (N : ℕ) : ∃ a b w w' : R,
      mk (I N) (a * b) = 1 ∧ mk (I N) a = mk (I N) (1 + m * w) ∧
      mk (I N) b = mk (I N) (1 + m * w') ∧
      mk (I N) (∏ i ∈ range p, (σ ^ i) a) = mk (I N) x := by
    have : Finite (R ⧸ I N) := hR.finite_quotient_natCast (factorial_ne_zero N)
    have h_fix : quotientNatMap σ N ! (mk (I N) x) = mk (I N) x :=
      congrArg (mk (I N)) hσx
    obtain ⟨z, ⟨w, hw⟩, ⟨w', hw'⟩, hz⟩ :=
      (isTameAtLevel_quotientNatMap h_tame N !).exists_norm_of_finite (hx.map (mk (I N))) h_fix
        (by simpa using map_dvd (mk (I N)) hx_one)
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z : R ⧸ I N)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((z⁻¹ : (R ⧸ I N)ˣ) : R ⧸ I N)
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨v', hv'⟩ := Ideal.Quotient.mk_surjective w'
    refine ⟨a, b, v, v', ?_, ?_, ?_, ?_⟩
    · rw [map_mul, ha, hb, Units.mul_inv]
    · rw [ha, map_add, map_one, map_mul, hv, ← hw, add_sub_cancel]
    · rw [hb, map_add, map_one, map_mul, hv', ← hw', add_sub_cancel]
    · rw [map_prod, ← hz]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [← ha]
      exact (quotientNatMap_pow_mk σ N ! i a).symm
  choose a b w w' h_inv h_a h_b h_norm using h_sol
  have hℓ (y y' : ℕ → R) (h : ∀ N, mk (I N) (y N) = mk (I N) (y' N)) : ℓ y = ℓ y' :=
    h_eq _ _ <| .of_forall fun N ↦ Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (h N))
  have h_one : ℓ a * ℓ b = 1 := by
    rw [← map_mul]
    exact (hℓ _ (fun _ ↦ 1) fun N ↦ by rw [Pi.mul_apply, h_inv, map_one]).trans (h_const 1)
  have h_level (y v : ℕ → R) (h : ∀ N, mk (I N) (y N) = mk (I N) (1 + m * v N)) :
      m ∣ ℓ y - 1 := by
    have h_split : (fun N ↦ 1 + m * v N) = 1 + (fun _ ↦ m) * v := rfl
    refine ⟨ℓ v, ?_⟩
    rw [hℓ _ _ h, h_split, map_add, map_one, map_mul, h_const, add_sub_cancel_left]
  refine ⟨⟨ℓ a, ℓ b, h_one, (mul_comm _ _).trans h_one⟩, h_level a w h_a, h_level b w' h_b, ?_⟩
  change ∏ i ∈ range p, (σ ^ i) (ℓ a) = x
  have h_iter (i : ℕ) : (σ ^ i) (ℓ a) = ℓ (fun N ↦ (σ ^ i) (a N)) := (h_comm (σ ^ i) a).symm
  simp only [h_iter]
  rw [← map_prod]
  refine (hℓ _ (fun _ ↦ x) fun N ↦ ?_).trans (h_const x)
  rw [Finset.prod_apply]
  exact h_norm N

end New

end TameDescent
