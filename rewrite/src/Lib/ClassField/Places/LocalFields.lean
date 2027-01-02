import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.ClassField.Places.ValuationSubrings
import Lib.General.Groups.ProfiniteCharacters

/-!
# Local fields: Frobenius, uniformisers, normalised valuation, extensions, unramified characters

Model. A local field is a field `k` with Galois group `Γ` of an algebraic closure `Ω` preserving a
valuation ring `A` (`New.IsLocalGalois`); `O = A ∩ k` is a discrete valuation ring whose residue
field has finite order `q`. Completeness is not assumed.

* Frobenius is `x ↦ x ^ q` on residues. On finitely many residues it is found by reducing one orbit
  polynomial, and compactness gives one element of `Γ` for all residues.
* Density of `Frobenius ^ n * inertia` is a statement about finitely many residues at a time, where
  every automorphism of a finite residue field is a power of Frobenius.
* Every non-zero number of `k` is a unit times a power of a uniformiser `π`; the order counts the
  power.
* For a finite extension `e * f = [k' : k]` is the count of `O' / π O'`, using a basis of `O'` over
  `O`.

Source: J.-P. Serre, Local Fields (1979), I §§4, 7, II §2; J. Neukirch, Algebraic Number Theory
(1999), I §9, II §9.
-/

noncomputable section

namespace New

open IsLocalRing Polynomial

/-! ## Orbit polynomials -/

section OrbitPoly

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] [G : IsProGalois Γ K Ω]

include G

/-- The product of `X - y` over the (finite) orbit of `x` has coefficients in `K`. -/
private lemma exists_orbit_poly (x : Ω) :
    ∃ (s : Finset Ω) (Q : K[X]), (∀ y, y ∈ s ↔ ∃ g : Γ, g • x = y) ∧
      Q.map (algebraMap K Ω) = ∏ y ∈ s, (X - C y) := by
  have h_fin : (Set.range fun g : Γ ↦ g • x).Finite :=
    (isLocallyConstant_smul (Γ := Γ) (K := K) x).range_finite
  obtain ⟨s, h_mem⟩ : ∃ s : Finset Ω, ∀ y, y ∈ s ↔ ∃ g : Γ, g • x = y :=
    ⟨h_fin.toFinset, fun y ↦ by simp⟩
  have h_lift : (∏ y ∈ s, (X - C y)) ∈ lifts (algebraMap K Ω) := by
    refine (lifts_iff_coeff_lifts _).mpr fun n ↦ G.isInvariant.isInvariant _ fun g ↦ ?_
    classical
    have h_image : s.image (fun y ↦ g • y) = s := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
        (Finset.card_image_of_injective s (MulAction.injective g)).ge
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h, rfl⟩ := (h_mem z).mp hz
      exact (h_mem _).mpr ⟨g * h, mul_smul g h x⟩
    have h_map : (∏ y ∈ s, (X - C y)).map (MulSemiringAction.toRingHom Γ Ω g) =
        ∏ y ∈ s, (X - C y) := by
      rw [Polynomial.map_prod]
      conv_rhs => rw [← h_image,
        Finset.prod_image fun a _ b _ h ↦ MulAction.injective g h]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      rw [Polynomial.map_sub, map_X, map_C]
      rfl
    conv_rhs => rw [← h_map, coeff_map]
    rfl
  obtain ⟨Q, hQ⟩ := (mem_lifts _).mp h_lift
  exact ⟨s, Q, h_mem, hQ⟩

end OrbitPoly

/-! ## Residues, Frobenius and density -/

section LocalFrobenius

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGalois Γ K A]

include L

/-- Two elements of `A` have the same residue iff they are congruent modulo the prime. -/
private lemma residue_eq_iff (x y : A) :
    residue A x = residue A y ↔ A.valuation ((x : Ω) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact A.valuation_lt_one_iff (x - y)

/-- The action of `g` on the valuation ring. -/
private def actA (g : Γ) : A ≃+* A where
  toFun x := ⟨g • (x : Ω), (mem_decompGroup_iff.mp (L.mem_decompGroup g) x).mpr x.2⟩
  invFun x := ⟨g⁻¹ • (x : Ω), (mem_decompGroup_iff.mp (L.mem_decompGroup g⁻¹) x).mpr x.2⟩
  left_inv x := Subtype.ext (inv_smul_smul g (x : Ω))
  right_inv x := Subtype.ext (smul_inv_smul g (x : Ω))
  map_mul' x y := Subtype.ext (smul_mul' g (x : Ω) y)
  map_add' x y := Subtype.ext (smul_add g (x : Ω) y)

private lemma residue_actA_congr (g : Γ) {x z : A} (h : residue A x = residue A z) :
    residue A (actA (K := K) g x) = residue A (actA (K := K) g z) := by
  rw [residue_eq_iff (K := K) (Γ := Γ)] at h ⊢
  show A.valuation (g • (x : Ω) - g • (z : Ω)) < 1
  rwa [← smul_sub, decompGroup.val_smul (L.mem_decompGroup g)]

/-- The inclusion of `A ∩ K` into `A`. -/
private def incl : valRingBelow K A →+* A :=
  ((algebraMap K Ω).comp (valRingBelow K A).subtype).codRestrict A
    fun c ↦ (A.valuation_le_one_iff _).mp c.2

private lemma isLocalHom_incl : IsLocalHom (incl (Γ := Γ) (K := K) (A := A)) := by
  refine ⟨fun c hc ↦ ?_⟩
  obtain ⟨d, hd⟩ := hc.exists_right_inv
  have h_val : algebraMap K Ω (c : K) * (d : Ω) = 1 := congrArg Subtype.val hd
  have hc0 : (c : K) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at h_val
    exact zero_ne_one h_val
  have h_inv : (c : K)⁻¹ ∈ valRingBelow K A := by
    show A.valuation (algebraMap K Ω (c : K)⁻¹) ≤ 1
    rw [map_inv₀, inv_eq_of_mul_eq_one_right h_val]
    exact (A.valuation_le_one_iff _).mpr d.2
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, h_inv⟩, Subtype.ext (mul_inv_cancel₀ hc0)⟩

/-- The orbit polynomial of an element of `A` is monic over `A ∩ K` and splits over `A`. -/
private lemma exists_orbit_poly_below (x : A) :
    ∃ (t : Finset A) (Q : (valRingBelow K A)[X]), x ∈ t ∧
      (∀ y ∈ t, ∃ g : Γ, g • (x : Ω) = y) ∧ Q.Monic ∧
      Q.map (incl (Γ := Γ) (K := K) (A := A)) = ∏ y ∈ t, (X - C y) := by
  classical
  have : IsProGalois Γ K Ω := L.toIsProGalois
  obtain ⟨s, Q, hs, hQ⟩ := exists_orbit_poly (Γ := Γ) (K := K) (x : Ω)
  have hA : ∀ y ∈ s, y ∈ A := by
    intro y hy
    obtain ⟨g, rfl⟩ := (hs y).mp hy
    exact (actA (K := K) g x).2
  let lift : {y // y ∈ s} ↪ A :=
    ⟨fun y ↦ ⟨y.1, hA y.1 y.2⟩, fun a b h ↦ Subtype.ext (congrArg (fun z : A ↦ (z : Ω)) h)⟩
  set t : Finset A := s.attach.map lift with ht
  have h_prod : (∏ y ∈ t, (X - C y)).map A.subtype = ∏ y ∈ s, (X - C y) := by
    rw [ht, Finset.prod_map, Polynomial.map_prod, ← Finset.prod_attach s fun y ↦ X - C y]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    rw [Polynomial.map_sub, map_X, map_C]
    rfl
  have hQm : Q.Monic := by
    refine monic_of_injective (algebraMap K Ω).injective ?_
    rw [hQ]
    exact monic_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y
  have h_lift : Q ∈ lifts (valRingBelow K A).subtype := by
    refine (lifts_iff_coeff_lifts _).mpr fun n ↦ ?_
    have h_coeff : Q.coeff n ∈ valRingBelow K A := by
      show A.valuation (algebraMap K Ω (Q.coeff n)) ≤ 1
      rw [← coeff_map, hQ, ← h_prod, coeff_map]
      exact (A.valuation_le_one_iff _).mpr (SetLike.coe_mem _)
    exact ⟨⟨_, h_coeff⟩, rfl⟩
  obtain ⟨Q₀, hQ₀, -, hQ₀m⟩ := lifts_and_natDegree_eq_and_monic h_lift hQm
  refine ⟨t, Q₀, ?_, fun y hy ↦ ?_, hQ₀m, ?_⟩
  · exact Finset.mem_map.mpr
      ⟨⟨x, (hs _).mpr ⟨1, one_smul Γ _⟩⟩, Finset.mem_attach _ _, rfl⟩
  · obtain ⟨z, -, rfl⟩ := Finset.mem_map.mp hy
    exact (hs _).mp z.2
  · refine Polynomial.map_injective A.subtype Subtype.val_injective ?_
    rw [h_prod, map_map, ← hQ, ← hQ₀, map_map]
    rfl

/-- Reducing and then extending scalars is the same as extending and then reducing. -/
private lemma map_residue_incl (Q : (valRingBelow K A)[X]) :
    letI := isLocalHom_incl (Γ := Γ) (K := K) (A := A)
    (Q.map (residue (valRingBelow K A))).map (ResidueField.map (incl (Γ := Γ))) =
      (Q.map (incl (Γ := Γ))).map (residue A) := by
  have := isLocalHom_incl (Γ := Γ) (K := K) (A := A)
  rw [map_map, map_map, ResidueField.map_comp_residue]

/-- On finitely many residues some element of `Γ` is `z ↦ z ^ q`. -/
private lemma exists_frob_finset (T : Finset A) :
    ∃ φ : Γ, ∀ x ∈ T, A.valuation (φ • (x : Ω) - (x : Ω) ^ residueCard K A) < 1 := by
  classical
  have := isLocalHom_incl (Γ := Γ) (K := K) (A := A)
  let : Algebra (ResidueField (valRingBelow K A)) (ResidueField A) :=
    (ResidueField.map (incl (Γ := Γ) (K := K) (A := A))).toAlgebra
  have : Finite (ResidueField (valRingBelow K A)) := L.finite_residue
  cases nonempty_fintype (ResidueField (valRingBelow K A))
  have h_alg : algebraMap (ResidueField (valRingBelow K A)) (ResidueField A) =
      ResidueField.map (incl (Γ := Γ) (K := K) (A := A)) := rfl
  have h_root : ∀ (x : A) (t : Finset A) (Q : (valRingBelow K A)[X]), x ∈ t →
      Q.map (incl (Γ := Γ)) = ∏ y ∈ t, (X - C y) →
      aeval (residue A x) (Q.map (residue (valRingBelow K A))) = 0 := by
    intro x t Q hx hQ
    rw [aeval_def, eval₂_eq_eval_map, h_alg, map_residue_incl, hQ, Polynomial.map_prod,
      eval_prod]
    exact Finset.prod_eq_zero hx (by simp)
  have h_int (x : A) : IsIntegral (ResidueField (valRingBelow K A)) (residue A x) := by
    obtain ⟨t, Q, hxt, -, hQm, hQ⟩ := exists_orbit_poly_below (Γ := Γ) (K := K) x
    exact ⟨Q.map (residue _), hQm.map _, h_root x t Q hxt hQ⟩
  -- a finite residue field containing all residues of `T`, and a generator `α` of its units
  let E := IntermediateField.adjoin (ResidueField (valRingBelow K A))
    (↑(T.image (residue A)) : Set (ResidueField A))
  have : FiniteDimensional (ResidueField (valRingBelow K A)) E :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      exact h_int x
  have : Finite E := Module.finite_of_finite (ResidueField (valRingBelow K A))
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Eˣ)
  obtain ⟨θ, hθ⟩ := residue_surjective (R := A) ((α : E) : ResidueField A)
  obtain ⟨t, Q, hθt, h_orb, -, hQ⟩ := exists_orbit_poly_below (Γ := Γ) (K := K) θ
  -- `α ^ q` is again a root of the reduced orbit polynomial, hence the residue of a conjugate
  have h_rootq : aeval (residue A θ ^ Fintype.card (ResidueField (valRingBelow K A)))
      (Q.map (residue (valRingBelow K A))) = 0 := by
    have h := aeval_algHom_apply
      (FiniteField.frobeniusAlgHom (ResidueField (valRingBelow K A)) (ResidueField A))
      (residue A θ) (Q.map (residue (valRingBelow K A)))
    simp only [FiniteField.coe_frobeniusAlgHom] at h
    rw [h, h_root θ t Q hθt hQ, zero_pow Fintype.card_ne_zero]
  rw [aeval_def, eval₂_eq_eval_map, h_alg, map_residue_incl, hQ, Polynomial.map_prod,
    eval_prod, Finset.prod_eq_zero_iff] at h_rootq
  obtain ⟨y, hy, h_zero⟩ := h_rootq
  simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at h_zero
  obtain ⟨φ, hφ⟩ := h_orb y hy
  have h_y : actA (K := K) φ θ = y := Subtype.ext hφ
  have hq : residueCard K A = Fintype.card (ResidueField (valRingBelow K A)) :=
    Nat.card_eq_fintype_card
  refine ⟨φ, fun x hx ↦ ?_⟩
  have h_res : residue A (actA (K := K) φ x) = residue A (x ^ residueCard K A) := by
    rw [map_pow, hq]
    by_cases h0 : residue A x = 0
    · have h := residue_actA_congr (K := K) φ (x := x) (z := 0) (by rw [h0, map_zero])
      rw [h, map_zero, map_zero, h0, zero_pow Fintype.card_ne_zero]
    · have hxE : residue A x ∈ E := IntermediateField.subset_adjoin _ _
        (Finset.mem_image_of_mem _ hx)
      have hz : (⟨_, hxE⟩ : E) ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
      obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr (hα (Units.mk0 _ hz))
      have h_pow : residue A x = residue A (θ ^ n) := by
        have h := congrArg (fun u : Eˣ ↦ ((u : E) : ResidueField A)) hn
        rw [map_pow, hθ]
        simpa using h.symm
      rw [residue_actA_congr (K := K) φ h_pow, map_pow, map_pow, h_y, ← h_zero, h_pow,
        map_pow, pow_right_comm]
  have h := (residue_eq_iff (Γ := Γ) (K := K) _ _).mp h_res
  exact_mod_cast h

private lemma exists_frob : ∃ φ : Γ, IsFrob A (residueCard K A) φ := by
  have : IsProGalois Γ K Ω := L.toIsProGalois
  have h_closed (x : A) : IsClosed
      {g : Γ | A.valuation (g • (x : Ω) - (x : Ω) ^ residueCard K A) < 1} :=
    isClosed_setOf_smul (Γ := Γ) (K := K) (x : Ω)
      fun y ↦ A.valuation (y - (x : Ω) ^ residueCard K A) < 1
  obtain ⟨φ, hφ⟩ := CompactSpace.iInter_nonempty h_closed fun T ↦ by
    obtain ⟨φ, hφ⟩ := exists_frob_finset (Γ := Γ) (K := K) T
    exact ⟨φ, Set.mem_iInter₂.mpr hφ⟩
  exact ⟨φ, L.mem_decompGroup φ, fun x hx ↦
    Set.mem_iInter.mp hφ ⟨x, (A.valuation_le_one_iff x).mp hx⟩⟩

/-- Let `H` contain `φ ^ f`, and let `T` be finite. Then `g ρ`, with `ρ ∈ H`, agrees on the
residues of `T` with one of `φ ^ a`, `a < f`. -/
private lemma exists_mem_frob_pow_finset {φ : Γ} (hφ : IsFrob A (residueCard K A) φ) (g : Γ)
    (H : Subgroup Γ) {f : ℕ} (hf : 0 < f) (hfH : φ ^ f ∈ H) (T : Finset A) :
    ∃ a < f, ∃ ρ ∈ H, ∀ x ∈ T,
      A.valuation (g • ρ • (x : Ω) - (x : Ω) ^ residueCard K A ^ a) < 1 := by
  classical
  have := isLocalHom_incl (Γ := Γ) (K := K) (A := A)
  let : Algebra (ResidueField (valRingBelow K A)) (ResidueField A) :=
    (ResidueField.map (incl (Γ := Γ) (K := K) (A := A))).toAlgebra
  have : Finite (ResidueField (valRingBelow K A)) := L.finite_residue
  cases nonempty_fintype (ResidueField (valRingBelow K A))
  have hq : residueCard K A = Fintype.card (ResidueField (valRingBelow K A)) :=
    Nat.card_eq_fintype_card
  have h_int (x : A) : IsIntegral (ResidueField (valRingBelow K A)) (residue A x) := by
    obtain ⟨t, Q, hxt, -, hQm, hQ⟩ := exists_orbit_poly_below (Γ := Γ) (K := K) x
    refine ⟨Q.map (residue _), hQm.map _, ?_⟩
    rw [eval₂_eq_eval_map, show algebraMap (ResidueField (valRingBelow K A)) (ResidueField A) =
      ResidueField.map (incl (Γ := Γ) (K := K) (A := A)) from rfl, map_residue_incl, hQ,
      Polynomial.map_prod, eval_prod]
    exact Finset.prod_eq_zero hxt (by simp)
  let E := IntermediateField.adjoin (ResidueField (valRingBelow K A))
    (↑(T.image (residue A)) : Set (ResidueField A))
  have : FiniteDimensional (ResidueField (valRingBelow K A)) E :=
    IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      exact h_int x
  have : Finite E := Module.finite_of_finite (ResidueField (valRingBelow K A))
  cases nonempty_fintype E
  -- `g` on residues, an automorphism over the residue field of `A ∩ K`
  let gbar : ResidueField A →ₐ[ResidueField (valRingBelow K A)] ResidueField A :=
    { (ResidueField.mapEquiv (actA (K := K) (A := A) g)).toRingHom with
      commutes' := fun c ↦ by
        obtain ⟨c, rfl⟩ := residue_surjective c
        have h_fix : actA (K := K) g (incl (Γ := Γ) c) = incl (Γ := Γ) c :=
          Subtype.ext (smul_algebraMap g (c : K))
        show residue A (actA (K := K) g (incl (Γ := Γ) c)) = residue A (incl (Γ := Γ) c)
        rw [h_fix] }
  have h_gbar (x : A) : gbar (residue A x) = residue A (actA (K := K) g x) := rfl
  -- on the finite field `E` it is a power of Frobenius
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow
    (ResidueField (valRingBelow K A)) E).surjective (gbar.restrictNormal E)
  obtain ⟨e, he⟩ : ∃ e, e + 1 = Module.finrank (ResidueField (valRingBelow K A)) E :=
    ⟨_, Nat.succ_pred_eq_of_pos Module.finrank_pos⟩
  have h_gE (z : ResidueField A) (hz : z ∈ E) :
      gbar z = z ^ residueCard K A ^ (n : ℕ) := by
    have h := AlgHom.restrictNormal_commutes gbar E ⟨z, hz⟩
    rw [← hn] at h
    simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, map_pow] at h
    rw [hq]
    exact h.symm
  have h_period (z : ResidueField A) (hz : z ∈ E) (m : ℕ) :
      z ^ residueCard K A ^ ((e + 1) * m) = z := by
    have h := FiniteField.pow_card_pow m (⟨z, hz⟩ : E)
    rw [Module.card_eq_pow_finrank (K := ResidueField (valRingBelow K A)), ← he,
      ← pow_mul] at h
    rw [hq]
    exact congrArg Subtype.val h
  obtain ⟨m, hm⟩ : ∃ m, m = f * ((n : ℕ) / f * e) := ⟨_, rfl⟩
  refine ⟨n % f, Nat.mod_lt _ hf, φ ^ m, ?_, fun x hx ↦ ?_⟩
  · rw [hm, pow_mul]
    exact H.pow_mem hfH _
  have hzE : residue A x ∈ E :=
    IntermediateField.subset_adjoin _ _ (Finset.mem_image_of_mem _ hx)
  have h_ρ : residue A (actA (K := K) (φ ^ m) x) = residue A (x ^ residueCard K A ^ m) := by
    refine (residue_eq_iff (Γ := Γ) (K := K) _ _).mpr ?_
    have h := (hφ.pow m).valuation_sub_pow_lt_one ((A.valuation_le_one_iff _).mpr x.2)
    exact_mod_cast h
  have h_exp : (n : ℕ) + m = (e + 1) * (f * ((n : ℕ) / f)) + n % f := by
    calc (n : ℕ) + m = (n % f + f * ((n : ℕ) / f)) + m := by rw [Nat.mod_add_div]
      _ = _ := by rw [hm]; ring
  have h_res : residue A (actA (K := K) g (actA (K := K) (φ ^ m) x)) =
      residue A (x ^ residueCard K A ^ (n % f)) := by
    rw [residue_actA_congr (K := K) g h_ρ, map_pow, map_pow, map_pow, ← h_gbar,
      h_gE _ hzE, ← pow_mul, ← pow_add, h_exp, pow_add, pow_mul, h_period _ hzE]
  have h := (residue_eq_iff (Γ := Γ) (K := K) _ _).mp h_res
  exact_mod_cast h

private lemma dense_frob_inertia {φ : Γ} (hφ : IsFrob A (residueCard K A) φ) :
    DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ) := by
  classical
  have : IsProGalois Γ K Ω := L.toIsProGalois
  intro g
  rw [mem_closure_iff]
  intro U hU hgU
  obtain ⟨S, hS⟩ := exists_finset_smul_eq_subset (Ω := Ω) (K := K) hU hgU
  -- `H` fixes the finitely many test numbers
  let H : Subgroup Γ := ⨅ x ∈ S, MulAction.stabilizer Γ x
  have h_open : IsOpen (H : Set Γ) := by
    simp only [H, Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun x _ ↦ L.isOpen_stabilizer x
  have : Finite (Γ ⧸ H) := H.quotient_finite_of_isOpen h_open
  obtain ⟨f, hf, -, hfH⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := H)) φ
  let C (a : ℕ) (x : A) : Set Γ :=
    {ρ | ρ ∈ H ∧ A.valuation (g • ρ • (x : Ω) - (x : Ω) ^ residueCard K A ^ a) < 1}
  have h_closed (a : ℕ) (x : A) : IsClosed (C a x) :=
    (H.isClosed_of_isOpen h_open).inter (isClosed_setOf_smul (Γ := Γ) (K := K) (x : Ω)
      fun y ↦ A.valuation (g • y - (x : Ω) ^ residueCard K A ^ a) < 1)
  obtain ⟨a, ρ, hρ⟩ : ∃ a ρ, ∀ x : A, ρ ∈ C a x := by
    by_contra! h
    have h_fin (a : ℕ) : ∃ T : Finset A, (Set.univ ∩ ⋂ x ∈ T, C a x) = ∅ := by
      refine isCompact_univ.elim_finite_subfamily_closed (C a) (h_closed a) ?_
      refine Set.eq_empty_of_forall_notMem fun ρ hρ ↦ ?_
      obtain ⟨x, hx⟩ := h a ρ
      exact hx (Set.mem_iInter.mp hρ.2 x)
    choose T hT using h_fin
    obtain ⟨a, ha, ρ, hρH, hρ⟩ := exists_mem_frob_pow_finset (K := K) hφ g H hf hfH
      ((Finset.range f).biUnion T)
    refine Set.eq_empty_iff_forall_notMem.mp (hT a) ρ
      ⟨Set.mem_univ _, Set.mem_iInter₂.mpr fun x hx ↦ ⟨hρH, hρ x ?_⟩⟩
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr ha, hx⟩
  have hρH : ρ ∈ H := (hρ 0).1
  have h_frob : IsFrob A (residueCard K A ^ a) (g * ρ) := by
    refine ⟨L.mem_decompGroup _, fun x hx ↦ ?_⟩
    rw [mul_smul]
    exact (hρ ⟨x, (A.valuation_le_one_iff x).mp hx⟩).2
  have h_ine : (φ ^ a)⁻¹ * (g * ρ) ∈ inertiaGroup Γ A :=
    (hφ.pow a).inv_mul_mem_inertiaGroup h_frob
  refine ⟨g * ρ, hS _ fun x hx ↦ ?_, ⟨(a, ⟨_, h_ine⟩), mul_inv_cancel_left _ _⟩⟩
  have h_fix : ρ • x = x := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hρH x) hx
  rw [mul_smul, h_fix]

private lemma isIntegral_below (x : valRingBelow Ω A) :
    IsIntegral (valRingBelow K A) (x : Ω) := by
  have hx : (x : Ω) ∈ A := (A.valuation_le_one_iff _).mp x.2
  obtain ⟨t, Q, hxt, -, hQm, hQ⟩ := exists_orbit_poly_below (Γ := Γ) (K := K) ⟨_, hx⟩
  refine ⟨Q, hQm, ?_⟩
  show eval₂ ((algebraMap K Ω).comp (valRingBelow K A).subtype) (x : Ω) Q = 0
  have h_map : Q.map ((algebraMap K Ω).comp (valRingBelow K A).subtype) =
      (∏ y ∈ t, (X - C y)).map A.subtype := by
    rw [← hQ, map_map]
    rfl
  rw [eval₂_eq_eval_map, h_map, Polynomial.map_prod, eval_prod]
  refine Finset.prod_eq_zero hxt ?_
  rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C]
  exact sub_self (x : Ω)

end LocalFrobenius

section

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

/-- Let `Γ` be the absolute Galois group of a henselian local field `K`, `A` the valuation ring of
the algebraic closure `Ω`, and `q` the order of the residue field of `A ∩ K`.
(a) There is an arithmetic Frobenius: `φ ∈ Γ` with `φ • x ≡ x ^ q` modulo the maximal ideal.
(b) For every such `φ`, the products `φ ^ n * i` (`n ≥ 0`, `i` in inertia) are dense in `Γ`.
(c) Every element of `A` (here `New.valRingBelow Ω A`) is integral over `A ∩ K`. -/
lemma IsLocalGalois.frobenius_spec [L : IsLocalGalois Γ K A] :
    (∃ φ : Γ, IsFrob A (residueCard K A) φ) ∧
    (∀ {φ : Γ}, IsFrob A (residueCard K A) φ →
      DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ)) ∧
    ∀ x : valRingBelow Ω A, IsIntegral (valRingBelow K A) (x : Ω) :=
  ⟨exists_frob, fun hφ ↦ dense_frob_inertia hφ, fun x ↦ isIntegral_below (Γ := Γ) x⟩

lemma IsLocalGalois.exists_isFrob [L : IsLocalGalois Γ K A] :
    ∃ φ : Γ, IsFrob A (residueCard K A) φ :=
  exists_frob

/-- For an arithmetic Frobenius `φ`, the products `φ ^ n * i` (`n : ℕ`, `i` in the inertia group
of `A`) are dense in `Γ`. -/
lemma IsLocalGalois.denseRange_frob_pow_mul_inertia [L : IsLocalGalois Γ K A] {φ : Γ}
    (hφ : IsFrob A (residueCard K A) φ) :
    DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ) :=
  dense_frob_inertia hφ

/-- Every element of `A` (as `New.valRingBelow Ω A`) is integral over `New.valRingBelow K A`. -/
lemma IsLocalGalois.isIntegral_valRingBelow [L : IsLocalGalois Γ K A] (x : valRingBelow Ω A) :
    IsIntegral (valRingBelow K A) (x : Ω) :=
  isIntegral_below (Γ := Γ) x

end

/-!
## Uniformisers and the normalised additive valuation

A non-zero number of `k` is a unit times `π ^ a`. For `x ∈ Ω`, some power of `x` has the valuation
of a number of `k`, so the order of `x` is rational.
-/

section LocalValuation

open Cohomology

variable {Γ k Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

/-- A uniformiser `π` of `k` lies in the maximal ideal of `A`: its valuation is below `1`. -/
lemma IsUniformiser.valuationVia_lt_one {π : k} (h : IsUniformiser A π) : valuationVia k A π < 1 :=
  (h π).mpr le_rfl

lemma dvd_iff_valuationVia_le {x y : valRingBelow k A} :
    x ∣ y ↔ valuationVia k A y ≤ valuationVia k A x := by
  constructor
  · rintro ⟨z, rfl⟩
    show A.valuation (algebraMap k Ω ((x : k) * (z : k))) ≤ A.valuation (algebraMap k Ω (x : k))
    rw [map_mul, map_mul]
    exact mul_le_of_le_one_right zero_le' z.2
  · intro h
    by_cases hx : (x : k) = 0
    · have h0 : A.valuation (algebraMap k Ω (y : k)) = 0 :=
        le_zero_iff.mp (by simpa [valuationVia, hx] using h)
      have hy : (y : k) = 0 :=
        (map_eq_zero (algebraMap k Ω)).mp ((Valuation.zero_iff _).mp h0)
      rw [show y = 0 from Subtype.ext hy]
      exact dvd_zero x
    · have h_mem : (y : k) / x ∈ valRingBelow k A := by
        show A.valuation (algebraMap k Ω ((y : k) / x)) ≤ 1
        rw [map_div₀, map_div₀]
        exact div_le_one_of_le₀ h zero_le'
      exact ⟨⟨_, h_mem⟩, Subtype.ext (mul_div_cancel₀ (y : k) hx).symm⟩

/-- The maximal ideal of `A ∩ k` consists of the elements of valuation below `1`. -/
private lemma mem_maximal_iff (x : valRingBelow k A) :
    x ∈ maximalIdeal (valRingBelow k A) ↔ valuationVia k A x < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_dvd_one, dvd_iff_valuationVia_le]
  simp [valuationVia, not_le]

/-- If A ∩ k is a discrete valuation ring, then π ∈ k is a uniformiser for A if and only if π
lies in A ∩ k and is irreducible there. -/
lemma isUniformiser_iff_irreducible [IsDiscreteValuationRing (valRingBelow k A)] {π : k} :
    IsUniformiser A π ↔ ∃ h : π ∈ valRingBelow k A, Irreducible (⟨π, h⟩ : valRingBelow k A) := by
  constructor
  · intro h
    have hπ := h.valuationVia_lt_one
    refine ⟨hπ.le, ?_⟩
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (valRingBelow k A)
    have h_dvd : (⟨π, hπ.le⟩ : valRingBelow k A) ∣ ϖ :=
      dvd_iff_valuationVia_le.mpr
        ((h _).mp ((mem_maximal_iff ϖ).mp ((mem_maximalIdeal _).mpr hϖ.not_isUnit)))
    have h_non : ¬ IsUnit (⟨π, hπ.le⟩ : valRingBelow k A) :=
      (mem_maximalIdeal _).mp ((mem_maximal_iff _).mpr hπ)
    exact Associated.irreducible ((hϖ.dvd_iff.mp h_dvd).resolve_left h_non) hϖ
  · rintro ⟨hπ, h_irr⟩ x
    have h_max := h_irr.maximalIdeal_eq
    have h_lt : valuationVia k A π < 1 :=
      (mem_maximal_iff ⟨π, hπ⟩).mp (by rw [h_max]; exact Ideal.mem_span_singleton_self _)
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx.trans_lt h_lt⟩
    have h_mem : (⟨x, hx.le⟩ : valRingBelow k A) ∈ maximalIdeal (valRingBelow k A) :=
      (mem_maximal_iff _).mpr hx
    rw [h_max, Ideal.mem_span_singleton, dvd_iff_valuationVia_le] at h_mem
    exact h_mem

/-- If all of Γ = Gal(Ω / k) maps the valuation subring A to itself, then for x ∈ Ω the power
x ^ m, with m the number of conjugates of x (the index of its stabiliser), has the valuation of an
element of k. -/
lemma Cohomology.exists_val_eq_pow_index [h_galois : IsProGalois Γ k Ω]
    (h_decomp : ∀ g : Γ, g ∈ decompGroup Γ A) (x : Ω) :
    ∃ c : k, valuationVia k A c = A.valuation x ^ (MulAction.stabilizer Γ x).index := by
  obtain ⟨s, Q, hs, hQ⟩ := exists_orbit_poly (Γ := Γ) (K := k) x
  -- the constant term of the orbit polynomial is the product of the conjugates, up to sign
  have h0 : algebraMap k Ω (Q.coeff 0) = ∏ y ∈ s, -y := by
    rw [← coeff_map, hQ, coeff_zero_eq_eval_zero, eval_prod]
    exact Finset.prod_congr rfl fun y _ ↦ by simp
  have h_val : ∀ y ∈ s, A.valuation (-y) = A.valuation x := by
    intro y hy
    obtain ⟨g, rfl⟩ := (hs y).mp hy
    rw [Valuation.map_neg, decompGroup.val_smul (h_decomp g)]
  have h_card : (MulAction.stabilizer Γ x).index = s.card := by
    rw [MulAction.index_stabilizer, ← Set.ncard_coe_finset]
    congr 1
    ext y
    rw [Finset.mem_coe, hs]
    rfl
  refine ⟨Q.coeff 0, ?_⟩
  show A.valuation (algebraMap k Ω (Q.coeff 0)) = _
  rw [h0, map_prod, Finset.prod_congr rfl h_val, Finset.prod_const, h_card]

/-- If π is a uniformiser of k for A and x in the valuation ring 𝒪 of k has the valuation of
π^a, then #(𝒪/x) = q^a, with q the order of the residue field. -/
lemma IsUniformiser.card_quotient_span_eq_pow (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) {x : valRingBelow k A} (a : ℕ)
    (hx : valuationVia k A x = valuationVia k A π ^ a) :
    Nat.card (valRingBelow k A ⧸ Ideal.span {x}) = residueCard k A ^ a := by
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := L.isDiscreteValuationRing
  obtain ⟨hπ, h_irr⟩ := isUniformiser_iff_irreducible.mp h
  obtain ⟨p, hp⟩ : ∃ p : valRingBelow k A, p = ⟨π, hπ⟩ := ⟨_, rfl⟩
  rw [← hp] at h_irr
  have h_pa : valuationVia k A ((p ^ a : valRingBelow k A) : k) = valuationVia k A π ^ a := by
    rw [hp]
    show A.valuation (algebraMap k Ω ((π : k) ^ a)) = _
    rw [map_pow, map_pow]
  have h_span : Ideal.span {x} = Ideal.span {p ^ a} :=
    Ideal.span_singleton_eq_span_singleton.mpr (associated_of_dvd_dvd
      (dvd_iff_valuationVia_le.mpr (by rw [h_pa, hx]))
      (dvd_iff_valuationVia_le.mpr (by rw [h_pa, hx])))
  have h_q : (Ideal.span {p}).toAddSubgroup.index = residueCard k A := by
    rw [← h_irr.maximalIdeal_eq]
    rfl
  -- each step of the filtration `(p ^ n)` has index `q`: multiply by `p ^ n`
  have h_pow (n : ℕ) : (Ideal.span {p ^ n}).toAddSubgroup.index = residueCard k A ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, Ideal.span_singleton_one, Submodule.top_toAddSubgroup,
        AddSubgroup.index_top, pow_zero]
    | succ n ih =>
      let μ : valRingBelow k A →+ valRingBelow k A := AddMonoidHom.mulLeft (p ^ n)
      have h_range : μ.range = (Ideal.span {p ^ n}).toAddSubgroup := by
        ext y
        show (∃ z, p ^ n * z = y) ↔ y ∈ Ideal.span {p ^ n}
        rw [Ideal.mem_span_singleton]
        exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩⟩
      have h_comap : (Ideal.span {p ^ (n + 1)}).toAddSubgroup.comap μ =
          (Ideal.span {p}).toAddSubgroup := by
        ext y
        show p ^ n * y ∈ Ideal.span {p ^ (n + 1)} ↔ y ∈ Ideal.span {p}
        rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton, pow_succ,
          mul_dvd_mul_iff_left (pow_ne_zero n h_irr.ne_zero)]
      have h_le : (Ideal.span {p ^ (n + 1)}).toAddSubgroup ≤
          (Ideal.span {p ^ n}).toAddSubgroup := fun y hy ↦
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow p n.le_succ)) hy
      rw [← AddSubgroup.relIndex_mul_index h_le, ih, ← h_range, ← AddSubgroup.index_comap,
        h_comap, h_q, pow_succ']
  rw [h_span]
  exact h_pow a

/-- A non-zero element of the local field k has the valuation of an integral power of the
uniformiser π. -/
lemma IsUniformiser.exists_valuationVia_eq_zpow (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) (x : k) (hx : x ≠ 0) :
    ∃ a : ℤ, valuationVia k A x = valuationVia k A π ^ a := by
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := L.isDiscreteValuationRing
  obtain ⟨hπ, h_irr⟩ := isUniformiser_iff_irreducible.mp h
  have h_int (y : valRingBelow k A) (hy : y ≠ 0) :
      ∃ n : ℕ, valuationVia k A y = valuationVia k A π ^ n := by
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy h_irr
    have h_unit : valuationVia k A ((u : valRingBelow k A) : k) = 1 := by
      refine le_antisymm (u : valRingBelow k A).2 ?_
      have h1 := dvd_iff_valuationVia_le.mp (isUnit_iff_dvd_one.mp u.isUnit)
      simpa [valuationVia] using h1
    refine ⟨n, ?_⟩
    rw [hu]
    show A.valuation (algebraMap k Ω (((u : valRingBelow k A) : k) * (π : k) ^ n)) = _
    rw [map_mul, map_mul, map_pow, map_pow]
    rw [show A.valuation (algebraMap k Ω ((u : valRingBelow k A) : k)) = 1 from h_unit, one_mul]
    rfl
  by_cases h_le : valuationVia k A x ≤ 1
  · obtain ⟨n, hn⟩ := h_int ⟨x, h_le⟩ fun h0 ↦ hx (congrArg Subtype.val h0)
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩
  · have h_inv : x⁻¹ ∈ valRingBelow k A :=
      ((valRingBelow k A).mem_or_inv_mem x).resolve_left h_le
    obtain ⟨n, hn⟩ := h_int ⟨x⁻¹, h_inv⟩ fun h0 ↦ inv_ne_zero hx (congrArg Subtype.val h0)
    refine ⟨-n, ?_⟩
    have h_eq : (valuationVia k A x)⁻¹ = valuationVia k A π ^ n := by
      rw [← hn]
      show _ = A.valuation (algebraMap k Ω x⁻¹)
      rw [map_inv₀, map_inv₀]
    rw [zpow_neg, zpow_natCast, ← h_eq, inv_inv]

/-- Let `Γ` be the Galois group of `Ω / k` as in `IsLocalGalois`. If `k` has a uniformiser `π`,
then there is an additive `f : Ωˣ → ℚ` with the property defining `New.ordRat`: for every
uniformiser `p` of `k`, every `x`, `n : ℕ` and `a : ℤ`, the `A`-valuation of `x ^ n` is that of
`p ^ a` exactly when `n * f x = a`. -/
lemma IsUniformiser.exists_addMonoidHom_valuation_pow_eq_iff (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) :
    ∃ f : DiscreteUnits Ω →+ ℚ, ∀ p : kˣ, IsUniformiser A p.val →
      ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
        A.valuation x.toMul ^ n = valuationVia k A p ^ a ↔ n * f x = a := by
  have : IsProGalois Γ k Ω := L.toIsProGalois
  obtain ⟨t, ht⟩ : ∃ t, t = valuationVia k A π := ⟨_, rfl⟩
  have ht0 : t ≠ 0 := by
    rw [ht]
    exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr π.ne_zero)
  have ht1 : t ≠ 1 := by
    rw [ht]
    exact h.valuationVia_lt_one.ne
  have h_inj (a b : ℤ) : t ^ a = t ^ b ↔ a = b :=
    (zpow_right_injective₀ (zero_lt_iff.mpr ht0) ht1).eq_iff
  -- `P x r`: the order of `x` is `r`
  let P (x : DiscreteUnits Ω) (r : ℚ) : Prop :=
    ∀ (n : ℕ) (a : ℤ), A.valuation (x.toMul : Ω) ^ n = t ^ a ↔ (n : ℚ) * r = a
  have h_of (x : DiscreteUnits Ω) (m : ℕ) (b : ℤ) (hm : 0 < m)
      (hb : A.valuation (x.toMul : Ω) ^ m = t ^ b) : P x (b / m) := by
    intro n a
    rw [← pow_left_inj₀ zero_le' zero_le' hm.ne', ← pow_mul, mul_comm n, pow_mul, hb,
      ← zpow_natCast (t ^ b), ← zpow_mul, ← zpow_natCast (t ^ a), ← zpow_mul, h_inj]
    have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    rw [← mul_div_assoc, div_eq_iff hm', mul_comm (n : ℚ)]
    exact_mod_cast Iff.rfl
  have h_ex (x : DiscreteUnits Ω) : ∃ r, P x r := by
    have : Finite (Γ ⧸ MulAction.stabilizer Γ (x.toMul : Ω)) :=
      Subgroup.quotient_finite_of_isOpen _ (L.isOpen_stabilizer _)
    have hm : 0 < (MulAction.stabilizer Γ (x.toMul : Ω)).index :=
      Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    obtain ⟨c, hc⟩ := exists_val_eq_pow_index (k := k) L.mem_decompGroup (x.toMul : Ω)
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0] at hc
      refine pow_ne_zero (MulAction.stabilizer Γ (x.toMul : Ω)).index
        ((Valuation.ne_zero_iff A.valuation).mpr x.toMul.ne_zero) (hc.symm.trans ?_)
      simp [valuationVia]
    obtain ⟨b, hb⟩ := h.exists_valuationVia_eq_zpow L c hc0
    rw [← ht] at hb
    exact ⟨_, h_of x _ b hm (hc.symm.trans hb)⟩
  choose f hf using h_ex
  have h_wit (x : DiscreteUnits Ω) : A.valuation (x.toMul : Ω) ^ (f x).den = t ^ (f x).num :=
    (hf x _ _).mpr (by rw [mul_comm]; exact Rat.mul_den_eq_num (f x))
  have h_uniq (x : DiscreteUnits Ω) (r : ℚ) (hr : P x r) : r = f x := by
    have h1 := (hr _ _).mp (h_wit x)
    have h2 : ((f x).den : ℚ) * f x = (f x).num := by
      rw [mul_comm]
      exact Rat.mul_den_eq_num (f x)
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (f x).den_ne_zero) (h1.trans h2.symm)
  have h_add (x y : DiscreteUnits Ω) : f (x + y) = f x + f y := by
    have h1 : A.valuation (x.toMul : Ω) ^ ((f x).den * (f y).den) =
        t ^ ((f x).num * (f y).den) := by
      rw [pow_mul, h_wit, zpow_mul, zpow_natCast]
    have h2 : A.valuation (y.toMul : Ω) ^ ((f x).den * (f y).den) =
        t ^ ((f y).num * (f x).den) := by
      rw [Nat.mul_comm (f x).den, pow_mul, h_wit, zpow_mul, zpow_natCast]
    have key : A.valuation ((x + y).toMul : Ω) ^ ((f x).den * (f y).den) =
        t ^ ((f x).num * (f y).den + (f y).num * (f x).den) := by
      rw [show (((x + y).toMul : Ωˣ) : Ω) = (x.toMul : Ω) * (y.toMul : Ω) from rfl, map_mul,
        mul_pow, h1, h2, zpow_add₀ ht0]
    refine (h_uniq (x + y) _ (h_of (x + y) _ _
      (Nat.mul_pos (f x).den_pos (f y).den_pos) key)).symm.trans ?_
    have hx0 : ((f x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f x).den_ne_zero
    have hy0 : ((f y).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f y).den_ne_zero
    conv_rhs => rw [← Rat.num_div_den (f x), ← Rat.num_div_den (f y), div_add_div _ _ hx0 hy0]
    push_cast
    ring
  -- all uniformisers have the same valuation
  have h_unif (p : kˣ) (hp : IsUniformiser A p.val) : t = valuationVia k A p := by
    rw [ht]
    exact ((hp π).mp h.valuationVia_lt_one).antisymm ((h p).mp hp.valuationVia_lt_one)
  exact ⟨AddMonoidHom.mk' f h_add, fun p hp x n a ↦ by rw [← h_unif p hp]; exact hf x n a⟩

/-- Let k be a henselian local field with uniformiser π. For x ∈ Ω^×, n ∈ ℕ and a ∈ ℤ, x^n and π^a
have equal A-valuation if and only if n·ord(x) = a, where ord is the order normalised on k. -/
lemma IsUniformiser.valuation_pow_eq_zpow_iff_mul_ordRat_eq (L : IsLocalGalois Γ k A) {π : kˣ}
    (h : IsUniformiser A π.val) {x : DiscreteUnits Ω} (n : ℕ) (a : ℤ) :
    A.valuation x.toMul ^ n = valuationVia k A π ^ a ↔ n * ordRat k A x = a :=
  valuation_pow_eq_iff_mul_ordRat_eq_of_exists k A (h.exists_addMonoidHom_valuation_pow_eq_iff L) π
    h x n a

/-- A uniformiser `π` of `k` has order `1` for the order `New.ordRat k A` normalised on `k`. -/
lemma IsUniformiser.ordRat_eq_one (L : IsLocalGalois Γ k A) {π : kˣ} (h : IsUniformiser A π.val) :
    ordRat k A (DiscreteUnits.ofBase Γ Ω (Additive.ofMul π)) = 1 := by
  have h1 := (h.valuation_pow_eq_zpow_iff_mul_ordRat_eq L
    (x := (DiscreteUnits.ofBase Γ Ω (Additive.ofMul π) : DiscreteUnits Ω)) 1 1).mp
    (by rw [pow_one, zpow_one]; rfl)
  simpa using h1

lemma IsLocalGalois.exists_isUniformiser (L : IsLocalGalois Γ k A) :
    ∃ π : kˣ, IsUniformiser A π.val := by
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := L.isDiscreteValuationRing
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible (valRingBelow k A)
  have hp0 : (p : k) ≠ 0 := fun h0 ↦ hp.ne_zero (Subtype.ext h0)
  exact ⟨Units.mk0 (p : k) hp0, isUniformiser_iff_irreducible.mpr ⟨p.2, hp⟩⟩

lemma IsLocalGalois.ordRat_eq_zero (L : IsLocalGalois Γ k A) {x : DiscreteUnits Ω} :
    ordRat k A x = 0 ↔ A x.toMul = 1 := by
  obtain ⟨π, hπ⟩ := L.exists_isUniformiser
  have h := hπ.valuation_pow_eq_zpow_iff_mul_ordRat_eq L (x := x) 1 0
  rw [pow_one, zpow_zero, Nat.cast_one, one_mul, Int.cast_zero] at h
  exact h.symm

end LocalValuation

/-! ## Finite extensions, ramification index and residue degree -/

section LocalExtension

open Module

universe w

variable {Γ k : Type*} {Ω : Type w} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω]
  [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [G : IsLocalGalois Γ k A]

/-- The order `q = residueCard k A` of the residue field of `O = A ∩ k` lies in the maximal ideal
of `A`: its valuation `A q` is less than `1`. -/
lemma valuation_residueCard_lt_one : A (residueCard k A) < 1 := by
  have : Finite (ResidueField (valRingBelow k A)) := G.finite_residue
  cases nonempty_fintype (ResidueField (valRingBelow k A))
  have h0 : residue (valRingBelow k A) (residueCard k A : valRingBelow k A) = 0 := by
    rw [map_natCast, show residueCard k A = Fintype.card (ResidueField (valRingBelow k A)) from
      Nat.card_eq_fintype_card]
    exact Nat.cast_card_eq_zero _
  rw [residue_eq_zero_iff, mem_maximal_iff] at h0
  simpa [valuationVia] using h0

variable (k A) in
/-- For fields `k` and `k'` inside `Ω`, at the valuation subring `A`: the number `e` is the
ramification index and `f` the residue degree of `k'` over `k`, and their product is `n`. -/
structure IsRamificationData (k' : Type*) [Field k'] [Algebra k' Ω] (n e f : ℕ) : Prop where
  /-- The product of `e` and `f` is `n`. -/
  mul_eq : e * f = n
  /-- The orders of the residue fields satisfy `q' = q ^ f`. -/
  residueCard_eq : residueCard k' A = residueCard k A ^ f
  /-- The normalised additive valuations satisfy `ord' = e • ord`. -/
  ordRat_eq : ordRat k' A = e • ordRat k A

variable (k A) in
/-- The field `k'` inside `Ω` is local with group `V ≤ Γ`, and its ramification index, residue
degree and valuation ring are those of an extension of `k` of degree `V.index`. -/
structure IsLocalExtension (V : Subgroup Γ) (k' : Type*) [Field k'] [Algebra k' Ω] : Prop where
  /-- The field `k'` is local with group `V`. -/
  isLocalGalois : IsLocalGalois V k' A
  /-- There are `e` and `f` with `e * f = V.index`, and `e = 1` if `V` contains inertia. -/
  exists_isRamificationData :
    ∃ e f : ℕ, IsRamificationData k A k' V.index e f ∧ (inertiaGroup Γ A ≤ V → e = 1)
  /-- For the valuation rings, `#(O' / n) = #(O / n) ^ V.index`; an infinite order is `0`. -/
  card_quotient (n : ℕ) :
    Nat.card (valRingBelow k' A ⧸ Ideal.span {(n : valRingBelow k' A)}) =
      Nat.card (valRingBelow k A ⧸ Ideal.span {(n : valRingBelow k A)}) ^ V.index

/-- If `π` has the valuation of `π' ^ e`, then the orders normalised on `k'` and on `k` satisfy
`ordRat k' A = e • ordRat k A`. -/
private lemma ordRat_eq_nsmul_of_valuationVia {V : Subgroup Γ} {k' : Type*}
    [Field k'] [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω] (L : IsLocalGalois V k' A)
    {π : kˣ} (hπ : IsUniformiser A π.val) {π' : k'ˣ} (hπ' : IsUniformiser A π'.val) {e : ℕ}
    (hπ_val : valuationVia k A π.val = valuationVia k' A π'.val ^ e) :
    ordRat k' A = e • ordRat k A := by
  refine AddMonoidHom.ext fun x ↦ ?_
  set r : ℚ := ordRat k A x with hr
  have h_k : A.valuation (x.toMul : Ω) ^ r.den = valuationVia k A π.val ^ r.num :=
    (hπ.valuation_pow_eq_zpow_iff_mul_ordRat_eq G r.den r.num).mpr
      (by rw [mul_comm]; exact Rat.mul_den_eq_num r)
  have h_k' : A.valuation (x.toMul : Ω) ^ r.den = valuationVia k' A π'.val ^ ((e : ℤ) * r.num) := by
    rw [zpow_mul, zpow_natCast, ← hπ_val]
    exact h_k
  have h_mul : (r.den : ℚ) * ordRat k' A x = ((e : ℤ) * r.num : ℤ) :=
    (hπ'.valuation_pow_eq_zpow_iff_mul_ordRat_eq L r.den _).mp h_k'
  show ordRat k' A x = e • r
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr r.den_ne_zero : (r.den : ℚ) ≠ 0) ?_
  have h_num : (r.den : ℚ) * r = r.num := by
    rw [mul_comm]
    exact Rat.mul_den_eq_num r
  rw [h_mul, nsmul_eq_mul, mul_left_comm, h_num]
  push_cast
  ring

/-- A finite extension of a local field is local. Given an open subgroup `V` of `Γ` and a finite
extension `k'` of `k` inside `Ω` with Galois group `V`, the field `k'` is local with group `V` and
ring `A`, and its ramification index, residue degree and valuation ring are those of an extension
of `k` of degree `V.index`. -/
lemma IsLocalGalois.isLocalExtension (V : OpenSubgroup Γ) (k' : Type*) [Field k'] [Algebra k' Ω]
    [IsProGalois (V : Subgroup Γ) k' Ω] [Algebra k k'] [IsScalarTower k k' Ω]
    [FiniteDimensional k k'] :
    IsLocalExtension k A (V : Subgroup Γ) k' := by
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := G.isDiscreteValuationRing
  have h_fin : Finite (ResidueField (valRingBelow k A)) := G.finite_residue
  have charZero_k : CharZero k := (algebraMap k Ω).charZero
  obtain ⟨π, hπ⟩ : ∃ π : kˣ, IsUniformiser A π.val := G.exists_isUniformiser
  obtain ⟨σ, hσ⟩ : ∃ σ : Γ, IsFrob A (residueCard k A) σ := G.exists_isFrob
  have h_index : V.index = finrank k k' :=
    (eq_fixingSubgroup_of_isProGalois (K := k) (L := k') (V := (V : Subgroup Γ))).2
  -- the ring `P` of `k'` is the integral closure of the ring `O` of `k`
  have h_closure : IsIntegralClosure (valRingBelow k' A) (valRingBelow k A) k' := by
    refine ⟨Subtype.val_injective, fun {x} ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
    · exact IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := valRingBelow k' A))
    · rintro ⟨y, rfl⟩
      have h := G.isIntegral_valRingBelow
        ⟨algebraMap k' Ω (y : k'), show A.valuation (algebraMap k' Ω (y : k')) ≤ 1 from y.2⟩
      exact (isIntegral_algebraMap_iff (algebraMap k' Ω).injective).mp h
  have h_noeth : IsNoetherianRing (valRingBelow k' A) :=
    IsIntegralClosure.isNoetherianRing (valRingBelow k A) k k' (valRingBelow k' A)
  have h_finite : Module.Finite (valRingBelow k A) (valRingBelow k' A) :=
    IsIntegralClosure.finite (valRingBelow k A) k k' (valRingBelow k' A)
  have faithful : FaithfulSMul (valRingBelow k A) (valRingBelow k' A) :=
    .tower_bot (valRingBelow k A) (valRingBelow k' A) k'
  have h_rank : finrank (valRingBelow k A) (valRingBelow k' A) = V.index :=
    (IsFractionRing.finrank_eq (valRingBelow k A) k (valRingBelow k' A) k').symm.trans
      h_index.symm
  -- in coordinates, `P / x` is `(O / x) ^ [k' : k]`
  have h_card (x : valRingBelow k A) :
      Nat.card (valRingBelow k' A ⧸
          Ideal.span {algebraMap (valRingBelow k A) (valRingBelow k' A) x}) =
        Nat.card (valRingBelow k A ⧸ Ideal.span {x}) ^ V.index := by
    let b := finBasis (valRingBelow k A) (valRingBelow k' A)
    let c : valRingBelow k' A →+ (Fin (finrank (valRingBelow k A) (valRingBelow k' A)) →
        valRingBelow k A) := b.equivFun.toAddEquiv.toAddMonoidHom
    have h_comap : (Ideal.span {algebraMap (valRingBelow k A) (valRingBelow k' A) x}).toAddSubgroup
        = (AddSubgroup.pi Set.univ fun _ ↦ (Ideal.span {x}).toAddSubgroup).comap c := by
      ext y
      show y ∈ Ideal.span {algebraMap (valRingBelow k A) (valRingBelow k' A) x} ↔
        ∀ i ∈ Set.univ, b.equivFun y i ∈ Ideal.span {x}
      simp only [Ideal.mem_span_singleton, Set.mem_univ, true_implies]
      constructor
      · rintro ⟨z, rfl⟩ i
        rw [← Algebra.smul_def, map_smul]
        exact dvd_mul_right x _
      · intro hy
        choose d hd using hy
        refine ⟨b.equivFun.symm d, b.equivFun.injective ?_⟩
        rw [← Algebra.smul_def, map_smul, LinearEquiv.apply_symm_apply]
        exact funext hd
    show (Ideal.span {algebraMap (valRingBelow k A) (valRingBelow k' A) x}).toAddSubgroup.index =
      (Ideal.span {x}).toAddSubgroup.index ^ V.index
    rw [h_comap, AddSubgroup.index_comap_of_surjective _ (f := c) b.equivFun.surjective,
      AddSubgroup.index_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h_rank]
  obtain ⟨π₀, hπ₀⟩ : ∃ π₀ : valRingBelow k A, (π₀ : k) = π :=
    ⟨⟨π, hπ.valuationVia_lt_one.le⟩, rfl⟩
  have hv₀ : valuationVia k' A (algebraMap (valRingBelow k A) (valRingBelow k' A) π₀ : k') =
      valuationVia k A π.val := by
    show A.valuation (algebraMap k' Ω (algebraMap k k' (π₀ : k))) = _
    rw [← IsScalarTower.algebraMap_apply, hπ₀]
  have h_q : Nat.card (valRingBelow k A ⧸ Ideal.span {π₀}) = residueCard k A := by
    rw [hπ.card_quotient_span_eq_pow G 1 (by rw [hπ₀, pow_one]), pow_one]
  have h_one_lt : 1 < residueCard k A := Finite.one_lt_card
  have L : IsLocalGalois (V : Subgroup Γ) k' A :=
    { mem_decompGroup := fun g ↦ G.mem_decompGroup g
      isDiscreteValuationRing :=
        { not_a_field' := fun h_bot ↦ by
            have h_mem : algebraMap (valRingBelow k A) (valRingBelow k' A) π₀ ∈
                maximalIdeal (valRingBelow k' A) :=
              (mem_maximal_iff _).mpr (hv₀.trans_lt hπ.valuationVia_lt_one)
            rw [h_bot, Ideal.mem_bot] at h_mem
            have h0 : π₀ = 0 := FaithfulSMul.algebraMap_injective
              (valRingBelow k A) (valRingBelow k' A) (by rw [h_mem, map_zero])
            exact π.ne_zero (hπ₀.symm.trans (congrArg Subtype.val h0)) }
      finite_residue := by
        have h_le : Ideal.span {algebraMap (valRingBelow k A) (valRingBelow k' A) π₀} ≤
            maximalIdeal (valRingBelow k' A) :=
          (Ideal.span_singleton_le_iff_mem _).mpr
            ((mem_maximal_iff _).mpr (hv₀.trans_lt hπ.valuationVia_lt_one))
        have : Finite (valRingBelow k' A ⧸
            Ideal.span {algebraMap (valRingBelow k A) (valRingBelow k' A) π₀}) := by
          refine Nat.finite_of_card_ne_zero ?_
          rw [h_card, h_q]
          exact pow_ne_zero _ (zero_lt_one.trans h_one_lt).ne'
        exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective h_le) }
  obtain ⟨π', hπ'⟩ := L.exists_isUniformiser
  -- the ramification index: `π` is a unit times `π' ^ e`
  obtain ⟨e, he⟩ : ∃ e : ℕ, valuationVia k A π.val = valuationVia k' A π'.val ^ e := by
    have := L.isDiscreteValuationRing
    obtain ⟨hπ'_mem, hπ'_irr⟩ := isUniformiser_iff_irreducible.mp hπ'
    have h0 : algebraMap (valRingBelow k A) (valRingBelow k' A) π₀ ≠ 0 := by
      intro h0
      have h1 : π₀ = 0 := FaithfulSMul.algebraMap_injective
        (valRingBelow k A) (valRingBelow k' A) (by rw [h0, map_zero])
      exact π.ne_zero (hπ₀.symm.trans (congrArg Subtype.val h1))
    obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hπ'_irr
    have h_unit : valuationVia k' A ((u : valRingBelow k' A) : k') = 1 := by
      refine le_antisymm (u : valRingBelow k' A).2 ?_
      have h1 := dvd_iff_valuationVia_le.mp (isUnit_iff_dvd_one.mp u.isUnit)
      simpa [valuationVia] using h1
    refine ⟨e, ?_⟩
    rw [← hv₀, hu]
    show A.valuation (algebraMap k' Ω (((u : valRingBelow k' A) : k') * (π' : k') ^ e)) = _
    rw [map_mul, map_mul, map_pow, map_pow]
    rw [show A.valuation (algebraMap k' Ω ((u : valRingBelow k' A) : k')) = 1 from h_unit, one_mul]
    rfl
  have : Finite (ResidueField (valRingBelow k' A)) := L.finite_residue
  set f : ℕ := finrank (ResidueField (valRingBelow k A)) (ResidueField (valRingBelow k' A))
    with hf
  have hq : residueCard k' A = residueCard k A ^ f := Module.natCard_eq_pow_finrank
  have h_ef : e * f = V.index := by
    have h_count := hπ'.card_quotient_span_eq_pow L
      (x := algebraMap (valRingBelow k A) (valRingBelow k' A) π₀) e (hv₀.trans he)
    rw [h_card, h_q, hq, ← pow_mul, mul_comm f] at h_count
    exact (Nat.pow_right_injective h_one_lt h_count).symm
  refine ⟨L, ⟨e, f, ⟨h_ef, hq, ordRat_eq_nsmul_of_valuationVia L hπ hπ' he⟩,
    fun (h_ine : inertiaGroup Γ A ≤ (V : Subgroup Γ)) ↦ ?_⟩, fun n ↦ ?_⟩
  swap
  · rw [← map_natCast (algebraMap (valRingBelow k A) (valRingBelow k' A))]
    exact h_card n
  -- a Frobenius of `k'` differs from `σ ^ f` by inertia, so `σ ^ f ∈ V`
  obtain ⟨τ, hτ⟩ : ∃ τ : (V : Subgroup Γ), IsFrob A (residueCard k' A) τ := L.exists_isFrob
  have h_pow : σ ^ f ∈ (V : Subgroup Γ) := by
    have h_frob : IsFrob A (residueCard k' A) (σ ^ f) := by simpa only [hq] using hσ.pow f
    have h := h_ine (h_frob.inv_mul_mem_inertiaGroup (τ := (τ : Γ)) hτ)
    exact inv_mem_iff.mp ((mul_mem_cancel_right τ.property).mp h)
  have h_pos : 0 < V.index := h_index ▸ finrank_pos
  have hf_pos : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h0 | h0
    · rw [h0, mul_zero] at h_ef
      omega
    · exact h0
  -- so `Γ / V` is covered by the cosets of `σ ^ m`, `m < f`
  have h_surj : Function.Surjective
      fun i : Fin f ↦ (QuotientGroup.mk (σ ^ (i : ℕ)) : Γ ⧸ (V : Subgroup Γ)) := by
    intro c
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective c
    have h_open : IsOpen {x : Γ | γ⁻¹ * x ∈ (V : Subgroup Γ)} :=
      V.isOpen'.preimage (continuous_const_mul γ⁻¹)
    obtain ⟨⟨m, i⟩, h⟩ := (IsLocalGalois.denseRange_frob_pow_mul_inertia hσ).exists_mem_open
      h_open ⟨γ, by simp⟩
    have h_m : γ⁻¹ * σ ^ m ∈ (V : Subgroup Γ) := by
      refine (mul_mem_cancel_right (h_ine i.2)).mp ?_
      rw [mul_assoc]
      exact h
    have h_mod : γ⁻¹ * σ ^ (m % f) ∈ (V : Subgroup Γ) := by
      refine (mul_mem_cancel_right ((V : Subgroup Γ).pow_mem h_pow (m / f))).mp ?_
      rw [mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]
      exact h_m
    exact ⟨⟨m % f, Nat.mod_lt _ hf_pos⟩, (QuotientGroup.eq.mpr h_mod).symm⟩
  have : Finite (Γ ⧸ (V : Subgroup Γ)) := Finite.of_surjective _ h_surj
  have h_le : V.index ≤ f := by
    have h := Nat.card_le_card_of_surjective _ h_surj
    rwa [Nat.card_eq_fintype_card (α := Fin f), Fintype.card_fin] at h
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_ef
    omega
  have he1 : e ≤ 1 := Nat.le_of_mul_le_mul_right (by rw [h_ef, one_mul]; exact h_le) hf_pos
  omega

/-- A finite extension of a local field is local: `New.IsLocalGalois.isLocalExtension`, with `k'` by
default the fixed field in `Ω` of the open subgroup `V` of `Γ`. -/
lemma IsLocalGalois.of_finite (V : OpenSubgroup Γ)
    (k' : Type w := fixedFieldOf (V : Subgroup Γ)) [Field k'] [Algebra k' Ω]
    [IsProGalois (V : Subgroup Γ) k' Ω] [Algebra k k'] [IsScalarTower k k' Ω]
    [FiniteDimensional k k'] :
    IsLocalExtension k A (V : Subgroup Γ) k' :=
  G.isLocalExtension V k'

/-- The fixed field of an open subgroup `V` of `Γ` is local, a finite extension of `k`
(`New.IsLocalExtension`). -/
lemma IsLocalGalois.isLocalExtension_fixedFieldOf (V : OpenSubgroup Γ) :
    IsLocalExtension k A (V : Subgroup Γ) (fixedFieldOf (V : Subgroup Γ)) :=
  G.isLocalExtension V (fixedFieldOf (V : Subgroup Γ))

/-- Over a local field `k`, an element of `Ωˣ` fixed by the inertia group has integral order,
for the order normalised on `k`. -/
lemma IsLocalGalois.exists_ordRat_eq_intCast {x : DiscreteUnits Ω}
    (h_fixed : ∀ g ∈ inertiaGroup Γ A, unitsRep g x = x) :
    ∃ n : ℤ, ordRat k A x = n := by
  obtain ⟨V, hV⟩ :
      ∃ V : OpenSubgroup Γ, ∀ g : Γ, g ∈ (V : Subgroup Γ) ↔ g • (x.toMul : Ω) = x.toMul :=
    ⟨⟨MulAction.stabilizer Γ _, G.isOpen_stabilizer _⟩, fun _ ↦ Iff.rfl⟩
  have h_ext : IsLocalExtension k A (V : Subgroup Γ) (fixedFieldOf (V : Subgroup Γ)) :=
    G.isLocalExtension_fixedFieldOf V
  have h_local := h_ext.isLocalGalois
  obtain ⟨e, f, h_data, h_unram⟩ := h_ext.exists_isRamificationData
  -- inertia fixes `x`, so the field of `x` is unramified
  have h_le : inertiaGroup Γ A ≤ (V : Subgroup Γ) := fun g hg ↦
    (hV g).mpr (congrArg (fun y : DiscreteUnits Ω ↦ ((y.toMul : Ωˣ) : Ω)) (h_fixed g hg))
  have h_ord : ordRat (fixedFieldOf (V : Subgroup Γ)) A = ordRat k A := by
    rw [h_data.ordRat_eq, h_unram h_le, one_smul]
  obtain ⟨π, hπ⟩ := h_local.exists_isUniformiser
  obtain ⟨y, hy⟩ : ∃ y : fixedFieldOf (V : Subgroup Γ), (y : Ω) = x.toMul :=
    ⟨⟨x.toMul, fun g ↦ (hV g).mp g.property⟩, rfl⟩
  have hy0 : y ≠ 0 := fun h0 ↦ x.toMul.ne_zero (hy.symm.trans (congrArg Subtype.val h0))
  obtain ⟨n, hn⟩ := hπ.exists_valuationVia_eq_zpow h_local y hy0
  have h_val : A.valuation (x.toMul : Ω) ^ 1 =
      valuationVia (fixedFieldOf (V : Subgroup Γ)) A π.val ^ n := by
    rw [pow_one, ← hy]
    exact hn
  have h := (hπ.valuation_pow_eq_zpow_iff_mul_ordRat_eq h_local 1 n).mp h_val
  rw [Nat.cast_one, one_mul, h_ord] at h
  exact ⟨n, h⟩

end LocalExtension

/-! ## Unramified characters with a given value at Frobenius -/

section UnramifiedCharacters

variable {Γ Ω k : Type*} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGalois Γ k A]

/-- For the Galois group `Γ` of `Ω` over `k` (`New.IsProGalois`), a compact space `Y`, a discrete
space `X` and a continuous `f : Γ × Y → X`, there is an open normal subgroup `U` of `Γ` with
`f (u, y) = f (1, y)` for all `u ∈ U` and all `y`. -/
lemma exists_openNormalSubgroup_apply_eq {Y X : Type*} [IsProGalois Γ k Ω] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace X] [DiscreteTopology X] {f : Γ × Y → X} (hf : Continuous f) :
    ∃ U : OpenNormalSubgroup Γ, ∀ u ∈ U, ∀ y : Y, f (u, y) = f (1, y) := by
  have h_ev : ∀ᶠ u in nhds (1 : Γ), ∀ y ∈ (Set.univ : Set Y), f (u, y) = f (1, y) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ ↦ ?_
    have h1 : ∀ᶠ z in nhds ((1 : Γ), y), f z = f (1, y) :=
      hf.continuousAt.preimage_mem_nhds ((isOpen_discrete {f (1, y)}).mem_nhds rfl)
    have h2 : ∀ᶠ z : Γ × Y in nhds ((1 : Γ), y), f (1, z.2) = f (1, y) :=
      (hf.comp (continuous_const.prodMk continuous_snd :
        Continuous fun z : Γ × Y ↦ ((1 : Γ), z.2))).continuousAt.preimage_mem_nhds
          ((isOpen_discrete {f (1, y)}).mem_nhds rfl)
    filter_upwards [h1, h2] with z a b
    exact a.trans b.symm
  obtain ⟨W, hW, hWo, h1W⟩ := mem_nhds_iff.mp h_ev
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWo h1W
  exact ⟨U, fun u hu y ↦ hW (hU hu) y (Set.mem_univ y)⟩

/-- Let `Γ` be the absolute Galois group of a local field `k` and `φ` an arithmetic Frobenius
(`New.IsFrob` for `q = residueCard k A`). For every `r` in `QZ = ℚ/ℤ` there is exactly one
continuous character `χ : Γ → ℚ/ℤ` (an element of `New.QZChar Γ`, applied as `χ.val`) that is
trivial on inertia and has `χ φ = r`. -/
lemma existsUnique_unramified_char {φ : Γ} (hφ : IsFrob A (residueCard k A) φ) (r : QZ) :
    ∃! χ : QZChar Γ, (∀ g ∈ inertiaGroup Γ A, χ.val g = 0) ∧ χ.val φ = r := by
  have : IsProGalois Γ k Ω := L.toIsProGalois
  have : IsAlgClosed Ω := L.toIsAlgClosed
  have : CharZero Ω := L.toCharZero
  have : Finite (ResidueField (valRingBelow k A)) := L.finite_residue
  have hq : 1 < residueCard k A := Finite.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m, m = addOrderOf r := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ (QZ.isAddTorsion r).addOrderOf_pos
  -- `N = q ^ m - 1`, prime to the residue characteristic
  obtain ⟨N, hN⟩ : ∃ N, N + 1 = residueCard k A ^ m :=
    ⟨residueCard k A ^ m - 1, Nat.sub_add_cancel (Nat.one_le_pow _ _ (zero_lt_one.trans hq))⟩
  have h_two : 1 < residueCard k A ^ m := Nat.one_lt_pow hm0.ne' hq
  have : NeZero N := ⟨by omega⟩
  have h_unit : A (N : Ω) = 1 := by
    have h_cast : (N : Ω) = (residueCard k A : Ω) ^ m - 1 := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast hN
    have h_small : A.valuation ((residueCard k A : Ω) ^ m) < A.valuation 1 := by
      rw [map_pow, map_one]
      exact pow_lt_one₀ zero_le' valuation_residueCard_lt_one hm0.ne'
    show A.valuation (N : Ω) = 1
    rw [h_cast, A.valuation.map_sub_eq_of_lt_right h_small, map_one]
  obtain ⟨u, hu⟩ : ∃ u, u = cyclotomicCharMod (Γ := Γ) Ω N φ := ⟨_, rfl⟩
  have hu_val : (u : ZMod N) = residueCard k A := hu ▸ hφ.cyclotomicCharMod_eq h_unit
  -- the class of `q` has order exactly `m` modulo `q ^ m - 1`
  have h_order : orderOf u = m := by
    rw [← orderOf_units, hu_val, orderOf_eq_iff hm0]
    refine ⟨?_, fun j hj hj0 h1 ↦ ?_⟩
    · rw [← Nat.cast_pow, ← hN, Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
    · have h_one : 1 < residueCard k A ^ j := Nat.one_lt_pow hj0.ne' hq
      have h_dvd : N ∣ residueCard k A ^ j - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h_one.le, Nat.cast_pow, h1, Nat.cast_one,
          sub_self]
      have h_lt : residueCard k A ^ j < residueCard k A ^ m := Nat.pow_lt_pow_right hq hj
      have := Nat.le_of_dvd (by omega) h_dvd
      omega
  have h_dense : DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ) :=
    L.denseRange_frob_pow_mul_inertia hφ
  have h_ker : IsOpen ((cyclotomicCharMod (Γ := Γ) Ω N).ker : Set Γ) := Fact.out
  -- every value of the character modulo `N` is a power of `u`
  have h_mem (g : Γ) : cyclotomicCharMod Ω N g ∈ Subgroup.zpowers u := by
    let H : Subgroup Γ := (Subgroup.zpowers u).comap (cyclotomicCharMod Ω N)
    have hH : IsOpen (H : Set Γ) := by
      refine Subgroup.isOpen_mono (H₁ := (cyclotomicCharMod (Γ := Γ) Ω N).ker) (fun x hx ↦ ?_) h_ker
      show cyclotomicCharMod Ω N x ∈ Subgroup.zpowers u
      rw [MonoidHom.mem_ker.mp hx]
      exact one_mem _
    have h_sub : Set.range (fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ)) ⊆ H := by
      rintro _ ⟨⟨n, i⟩, rfl⟩
      show cyclotomicCharMod Ω N (φ ^ n * (i : Γ)) ∈ Subgroup.zpowers u
      rw [map_mul, map_pow, cyclotomicCharMod_eq_one_of_mem_inertiaGroup i.2 h_unit, mul_one, ← hu]
      exact pow_mem (Subgroup.mem_zpowers u) n
    exact closure_minimal h_sub (H.isClosed_of_isOpen hH) (h_dense g)
  choose j hj using fun g ↦ Subgroup.mem_zpowers_iff.mp (h_mem g)
  have h_wd (a b : ℤ) (h : u ^ a = u ^ b) : a • r = b • r := by
    rw [zpow_eq_zpow_iff_modEq, h_order, hm] at h
    exact zsmul_eq_zsmul_iff_modEq.mpr h
  have h_cont : Continuous fun g : Γ ↦ j g • r := by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).mpr fun g ↦
      ⟨(fun x ↦ g⁻¹ * x) ⁻¹' ((cyclotomicCharMod (Γ := Γ) Ω N).ker : Set Γ),
        h_ker.preimage (continuous_const_mul g⁻¹), ?_, fun x hx ↦ h_wd _ _ ?_⟩)
    · show g⁻¹ * g ∈ (cyclotomicCharMod (Γ := Γ) Ω N).ker
      rw [inv_mul_cancel]
      exact one_mem _
    · have h1 : cyclotomicCharMod Ω N (g⁻¹ * x) = 1 := hx
      rw [map_mul, map_inv, inv_mul_eq_one] at h1
      rw [hj, hj, h1]
  have h_mul (g h : Γ) : j (g * h) • r = j g • r + j h • r := by
    rw [← add_zsmul]
    refine h_wd _ _ ?_
    rw [zpow_add, hj, hj, hj, map_mul]
  obtain ⟨χ, hχ⟩ : ∃ χ : QZChar Γ, ∀ g, χ.val g = j g • r :=
    ⟨⟨fun g ↦ j g • r, h_cont, fun g h ↦ by simpa using h_mul g h⟩, fun _ ↦ rfl⟩
  have h_val (ψ : QZChar Γ) (h1 : ∀ g ∈ inertiaGroup Γ A, ψ.val g = 0) (h2 : ψ.val φ = r)
      (n : ℕ) (i : inertiaGroup Γ A) : ψ.val (φ ^ n * (i : Γ)) = n • r := by
    show (QZChar.toHom ψ (φ ^ n * (i : Γ))).toAdd = n • r
    rw [map_mul, map_pow, toAdd_mul, toAdd_pow]
    show n • ψ.val φ + ψ.val i = n • r
    rw [h2, h1 i i.2, add_zero]
  have hχI : ∀ g ∈ inertiaGroup Γ A, χ.val g = 0 := by
    intro g hg
    rw [hχ, h_wd (j g) 0 (by
      rw [hj, zpow_zero, cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg h_unit]), zero_zsmul]
  have hχφ : χ.val φ = r := by
    rw [hχ, h_wd (j φ) 1 (by rw [hj, zpow_one, hu]), one_zsmul]
  refine ⟨χ, ⟨hχI, hχφ⟩, fun ψ hψ ↦ Subtype.ext ?_⟩
  refine h_dense.equalizer ψ.2.1 χ.2.1 (funext fun p ↦ ?_)
  exact (h_val ψ hψ.1 hψ.2 p.1 p.2).trans (h_val χ hχI hχφ p.1 p.2).symm

end UnramifiedCharacters

end New

end
