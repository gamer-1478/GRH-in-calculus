import Lib.Base

/-!
# A tube lemma, and procyclic images of ℓ-adic characters

A character `κ : Γ → ℤ_ℓˣ` is studied through its residues modulo `ℓ^(k+2)`: a sequence of
compatible congruences, `x` and `y` being close when their residues agree to a high level.
At each level the residues form a cyclic group; compactness (nested nonempty closed sets) produces
one element generating every level.
-/

/-! ## Open subgroups, a tube lemma, congruences -/

/-- The subgroup `U` of `G` is an open subset of `G`. -/
@[to_additive]
protected abbrev Subgroup.IsOpen {G : Type*} [Group G] [TopologicalSpace G] (U : Subgroup G) :
    Prop := IsOpen (X := G) U

/-- Tube lemma: finitely many product neighbourhoods cover `{x₀} × K`. -/
lemma IsCompact.eventually_forall_mem {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {K : Set Y} {x₀ : X} (hK : IsCompact K) (f : X → Y → Z) (W : Set Z)
    (h_nhds : ∀ y ∈ K, W ∈ nhds (f x₀ y)) (hf : Continuous f.uncurry := by fun_prop) :
    ∀ᶠ x : X in nhds x₀, ∀ y ∈ K, f x y ∈ W := by
  have box : ∀ y ∈ K, ∃ U ∈ nhds x₀, ∃ V ∈ nhds y, ∀ x ∈ U, ∀ z ∈ V, f x z ∈ W := by
    intro y hy
    have : f.uncurry ⁻¹' W ∈ nhds (x₀, y) := hf.continuousAt (h_nhds y hy)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 this
    exact ⟨U, hU, V, hV, fun x hx z hz ↦ hUV (Set.mk_mem_prod hx hz)⟩
  choose! U hU V hV hUV using box
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V hV
  filter_upwards [(Filter.biInter_finset_mem t).2 fun y hy ↦ hU y (htK y hy)] with x hx z hz
  obtain ⟨y, hyt, hzV⟩ := Set.mem_iUnion₂.1 (hcover hz)
  exact hUV y (htK y hyt) x (Set.mem_iInter₂.1 hx y hyt) z hzV

/-- The ε–δ form on metric spaces: `f x y → f x₀ y` uniformly for `y` in a compact set.
Proof by Bolzano–Weierstrass. -/
lemma IsCompact.forall_exists_dist_lt {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
    [MetricSpace Z] {K : Set Y} (hK : IsCompact K) (f : X → Y → Z) (hf : Continuous f.uncurry)
    (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, dist x x₀ < δ → ∀ y ∈ K, dist (f x y) (f x₀ y) < ε := by
  by_contra h
  push_neg at h
  choose x hx y hy hfar using fun n : ℕ ↦ h (1 / (n + 1)) (by positivity)
  obtain ⟨yLim, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hy
  have hx0 : Filter.Tendsto x Filter.atTop (nhds x₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hx n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := (hf.tendsto (x₀, yLim)).comp ((hx0.comp hφ.tendsto_atTop).prodMk_nhds hlim)
  have h2 := (hf.tendsto (x₀, yLim)).comp
    ((tendsto_const_nhds (x := x₀) (f := Filter.atTop)).prodMk_nhds hlim)
  have h0 := h1.dist h2
  rw [dist_self] at h0
  exact absurd (ge_of_tendsto' h0 fun n ↦ hfar (φ n)) (not_le.2 hε)

/-- Congruence modulo `a` is divisibility of the difference by `a`. -/
lemma Ideal.mk_span_eq_iff_dvd_sub {R : Type*} [CommRing R] {a x y : R} :
    Quotient.mk (span {a}) x = Quotient.mk (span {a}) y ↔ a ∣ x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-! ## Units modulo `2^(k+2)` -/

section ProcyclicImage

open PadicInt Subgroup ZMod

/-- The powers of 5 have index 2 among the units modulo `2^(k+2)`. -/
lemma ZMod.index_zpowers_unitOfCoprime_five (k : ℕ) (h_coprime : Nat.Coprime 5 (2 ^ (k + 2))) :
    (zpowers (unitOfCoprime 5 h_coprime)).index = 2 := by
  have order : orderOf (unitOfCoprime 5 h_coprime) = 2 ^ k := by
    rw [← orderOf_units, coe_unitOfCoprime, Nat.cast_ofNat, orderOf_five]
  have total : Nat.card (ZMod (2 ^ (k + 2)))ˣ = 2 * 2 ^ k := by
    rw [Nat.card_eq_fintype_card, card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega), show k + 2 - 1 = k + 1 by omega, pow_succ]
    omega
  have lagrange := index_mul_card (zpowers (unitOfCoprime 5 h_coprime))
  rw [Nat.card_zpowers, order, total] at lagrange
  exact Nat.mul_right_cancel (pow_pos two_pos k) lagrange

/-- A unit modulo `2^(k+2)` that is `≡ 1 (mod 4)` is a power of 5: the other coset is `-5^m`,
and `-5^m ≡ 3 (mod 4)`. -/
lemma ZMod.mem_zpowers_five_of_mod_four (k : ℕ) (h_coprime : Nat.Coprime 5 (2 ^ (k + 2)))
    (u : (ZMod (2 ^ (k + 2)))ˣ)
    (hu : ZMod.castHom (show 4 ∣ 2 ^ (k + 2) from pow_dvd_pow 2 (by omega : 2 ≤ k + 2)) (ZMod 4)
      u = 1) :
    u ∈ zpowers (unitOfCoprime 5 h_coprime) := by
  set red := ZMod.castHom (show 4 ∣ 2 ^ (k + 2) from pow_dvd_pow 2 (by omega : 2 ≤ k + 2))
    (ZMod 4) with hred
  set five := unitOfCoprime 5 h_coprime with hfive
  have red_pow : ∀ v ∈ zpowers five, red (v : ZMod (2 ^ (k + 2))) = 1 := by
    intro v hv
    obtain ⟨m, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 (mem_powers_iff_mem_zpowers.2 hv)
    have h5 : red (five : ZMod (2 ^ (k + 2))) = 1 := by
      rw [hfive, coe_unitOfCoprime, map_natCast]
      decide
    rw [Units.val_pow_eq_pow_val, map_pow, h5, one_pow]
  have neg_one : (-1 : (ZMod (2 ^ (k + 2)))ˣ) ∉ zpowers five := by
    intro h
    have := red_pow _ h
    rw [Units.val_neg, Units.val_one, map_neg, map_one] at this
    exact absurd this (by decide)
  by_contra hmem
  have : -1 * u ∈ zpowers five :=
    (mul_mem_iff_of_index_two (index_zpowers_unitOfCoprime_five k h_coprime)).2
      (iff_of_false neg_one hmem)
  have := red_pow _ this
  rw [neg_one_mul, Units.val_neg, map_neg, hu] at this
  exact absurd this (by decide)

/-! ## Residues of an ℓ-adic character -/

/-- Residues modulo `ℓ^n` are locally constant: they agree on balls of radius `ℓ^(-n)`. -/
lemma PadicInt.isLocallyConstant_toZModPow {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) :
    IsLocallyConstant (toZModPow n : ℤ_[ℓ] → ZMod (ℓ ^ n)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  have hr : (0 : ℝ) < (ℓ : ℝ) ^ (-n : ℤ) :=
    zpow_pos (by exact_mod_cast (Fact.out : ℓ.Prime).pos) _
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hmem : y - x ∈ RingHom.ker (toZModPow n : ℤ_[ℓ] →+* ZMod (ℓ ^ n)) := by
    rw [ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
    exact (Metric.mem_ball.1 hy).le
  rwa [RingHom.mem_ker, map_sub, sub_eq_zero] at hmem

/-- The residue of the character `κ` modulo `ℓ^(k+2)`. -/
noncomputable def New.Selmer.residueChar {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    (κ : Γ →* ℤ_[ℓ]ˣ) (k : ℕ) : Γ →* (ZMod (ℓ ^ (k + 2)))ˣ :=
  (Units.map (toZModPow (k + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (k + 2))).toMonoidHom).comp κ

namespace New.Selmer

variable {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]

lemma isLocallyConstant_residueChar [TopologicalSpace Γ] {κ : Γ →* ℤ_[ℓ]ˣ} (hκ : Continuous κ)
    (k : ℕ) : IsLocallyConstant (residueChar κ k) := by
  have h : IsLocallyConstant fun x ↦ toZModPow (k + 2) (κ x : ℤ_[ℓ]) :=
    (isLocallyConstant_toZModPow (k + 2)).comp_continuous (Units.continuous_val.comp hκ)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 h x] with y hy
  exact Units.ext hy

/-- Residues at consecutive levels are compatible. -/
lemma castHom_residueChar (κ : Γ →* ℤ_[ℓ]ˣ) (k : ℕ) (x : Γ) :
    Units.map (ZMod.castHom (pow_dvd_pow ℓ (by omega : k + 2 ≤ k + 1 + 2))
      (ZMod (ℓ ^ (k + 2)))).toMonoidHom (residueChar κ (k + 1) x) = residueChar κ k x :=
  Units.ext (cast_toZModPow (k + 2) (k + 1 + 2) (by omega) (κ x : ℤ_[ℓ]))

/-- A value of `κ` is determined by all its residues. -/
lemma eq_one_of_residueChar (κ : Γ →* ℤ_[ℓ]ˣ) (x : Γ) (h : ∀ k, residueChar κ k x = 1) :
    κ x = 1 := by
  refine Units.ext (ext_of_toZModPow.1 fun n ↦ ?_)
  have hn : toZModPow (n + 2) (κ x : ℤ_[ℓ]) = 1 := congrArg Units.val (h n)
  rw [Units.val_one, map_one, ← cast_toZModPow n (n + 2) (by omega), hn]
  exact ZMod.cast_one (pow_dvd_pow ℓ (by omega))

/-- The residue group at each level is cyclic. -/
lemma exists_generator_level (κ : Γ →* ℤ_[ℓ]ˣ) (hκ_four : ∀ g : Γ, 4 ∣ (κ g).val - 1) (k : ℕ) :
    ∃ γ : Γ, ∀ g : Γ, residueChar κ k g ∈ zpowers (residueChar κ k γ) := by
  have cyc : IsCyclic (residueChar κ k).range := by
    obtain hℓ | rfl := em' (ℓ = 2)
    · have : IsCyclic (ZMod (ℓ ^ (k + 2)))ˣ := isCyclic_units_of_prime_pow ℓ Fact.out hℓ _
      infer_instance
    have h_five : Nat.Coprime 5 (2 ^ (k + 2)) := Nat.Coprime.pow_right _ (by decide)
    refine isCyclic_of_le (H' := zpowers (unitOfCoprime 5 h_five)) ?_
    rintro _ ⟨g, rfl⟩
    refine ZMod.mem_zpowers_five_of_mod_four k h_five _ ?_
    obtain ⟨c, hc⟩ := hκ_four g
    have hκg : (κ g).val = 1 + 4 * c := by linear_combination hc
    have h4 : (4 : ZMod 4) = 0 := by decide
    have dvd : 4 ∣ 2 ^ (k + 2) := pow_dvd_pow 2 (by omega : 2 ≤ k + 2)
    change ZMod.castHom dvd (ZMod 4) (toZModPow (k + 2) (κ g).val) = 1
    rw [hκg, map_add, map_mul, map_one, map_ofNat, map_add, map_mul, map_one, map_ofNat, h4,
      zero_mul, add_zero]
  obtain ⟨⟨_, γ, rfl⟩, hγ⟩ := cyc.exists_generator
  refine ⟨γ, fun g ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (hγ ⟨_, g, rfl⟩)
  exact mem_zpowers_iff.2 ⟨n, congrArg Subtype.val hn⟩

/-- One element whose residues generate at every level. -/
lemma exists_generator_all_levels [TopologicalSpace Γ] [CompactSpace Γ] {κ : Γ →* ℤ_[ℓ]ˣ}
    (hκ : Continuous κ) (hκ_four : ∀ g : Γ, 4 ∣ (κ g).val - 1) :
    ∃ γ : Γ, ∀ (k : ℕ) (g : Γ), residueChar κ k g ∈ zpowers (residueChar κ k γ) := by
  set F : ℕ → Set Γ := fun k ↦
    {γ | ∀ g, residueChar κ k g ∈ zpowers (residueChar κ k γ)} with hF
  have closed : ∀ k, IsClosed (F k) := fun k ↦
    isOpen_compl_iff.1 (isLocallyConstant_residueChar hκ k
      {z | ∀ g, residueChar κ k g ∈ zpowers z}ᶜ)
  have nested : ∀ k, F (k + 1) ⊆ F k := by
    intro k γ hγ g
    obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (hγ g)
    refine mem_zpowers_iff.2 ⟨n, ?_⟩
    rw [← castHom_residueChar κ k γ, ← castHom_residueChar κ k g, ← map_zpow, hn]
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F nested
    (fun k ↦ exists_generator_level κ hκ_four k) (closed 0).isCompact closed
  exact ⟨γ, fun k ↦ Set.mem_iInter.1 hγ k⟩

end New.Selmer

/-- There is a continuous `μ` with `ker μ ≤ ker κ` and cyclic residues at every level; `κ` itself
works, for `ℓ = 2` too. -/
lemma New.Selmer.exists_isCyclic_range_toZModPow {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ)
    (hκ_four : ∀ g : Γ, 4 ∣ (κ g).val - 1) :
    ∃ μ : Γ →* ℤ_[ℓ]ˣ,
      (∀ k : ℕ, IsCyclic ((Units.map
        (toZModPow (k + 2) : ℤ_[ℓ] →+* ZMod (ℓ ^ (k + 2))).toMonoidHom).comp μ).range) ∧
      Continuous μ ∧ μ.ker ≤ κ.ker := by
  refine ⟨κ, fun k ↦ ?_, hκ, le_rfl⟩
  change IsCyclic (residueChar κ k).range
  obtain ⟨γ, hγ⟩ := exists_generator_level κ hκ_four k
  refine isCyclic_of_le (H' := zpowers (residueChar κ k γ)) ?_
  rintro _ ⟨g, rfl⟩
  exact hγ g

/-- Procyclic image: for some `γ`, every open subgroup containing `γ` and `ker κ` is everything. -/
lemma New.Selmer.exists_procyclic_generator {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] [CompactSpace Γ] [ContinuousMul Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ)
    (hκ_four : ∀ g : Γ, 4 ∣ (κ g).val - 1) :
    ∃ γ : Γ, ∀ S : Subgroup Γ, κ.ker ≤ S → S.IsOpen → γ ∈ S → ∀ g : Γ, g ∈ S := by
  obtain ⟨γ, hγ⟩ := exists_generator_all_levels hκ hκ_four
  refine ⟨γ, fun S S_ker S_open hγS g ↦ ?_⟩
  -- some level of congruence already lies inside `S`
  obtain ⟨k, hk⟩ : ∃ k, ∀ x, residueChar κ k x = 1 → x ∈ S := by
    by_contra h
    push Not at h
    set F : ℕ → Set Γ := fun k ↦ {x | residueChar κ k x = 1} ∩ (S : Set Γ)ᶜ with hF
    have closed : ∀ k, IsClosed (F k) := fun k ↦
      (isOpen_compl_iff.1 (isLocallyConstant_residueChar hκ k {1}ᶜ)).inter S_open.isClosed_compl
    have nested : ∀ k, F (k + 1) ⊆ F k := by
      rintro k x ⟨hx, hxS⟩
      refine ⟨?_, hxS⟩
      change residueChar κ k x = 1
      rw [← castHom_residueChar κ k x, show residueChar κ (k + 1) x = 1 from hx, map_one]
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F nested
      h (closed 0).isCompact closed
    rw [Set.mem_iInter] at hx
    have : κ x = 1 := eq_one_of_residueChar κ x fun k ↦ (hx k).1
    exact (hx 0).2 (S_ker (MonoidHom.mem_ker.2 this))
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (hγ k g)
  have h_mem : (γ ^ m)⁻¹ * g ∈ S := hk _ (by rw [map_mul, map_inv, map_zpow, hm, inv_mul_cancel])
  simpa using S.mul_mem (S.zpow_mem hγS m) h_mem

/-- `γ` generates `Γ` modulo `ker κ`: the only closed subgroup containing `γ` and `ker κ` is `Γ`. -/
def MonoidHom.IsGeneratorModKer {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
    (κ : Γ →* A) (γ : Γ) : Prop :=
  ∀ S : Subgroup Γ, IsClosed (S : Set Γ) → κ.ker ≤ S → γ ∈ S → S = ⊤

lemma MonoidHom.IsGeneratorModKer.inv {Γ A : Type*} [Group Γ] [TopologicalSpace Γ] [Group A]
    {κ : Γ →* A} {γ : Γ} (hγ : κ.IsGeneratorModKer γ) : κ.IsGeneratorModKer γ⁻¹ :=
  fun S S_closed S_ker h_mem ↦ hγ S S_closed S_ker (inv_mem_iff.1 h_mem)

/-- Every `g` is `h q` with `h ∈ ker κ` and `q` a limit of powers of `γ`. -/
lemma MonoidHom.IsGeneratorModKer.exists_mul_eq {Γ A : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [CompactSpace Γ] [Group A] {κ : Γ →* A} {γ : Γ}
    (hγ : κ.IsGeneratorModKer γ) (h_ker : IsClosed (κ.ker : Set Γ)) (g : Γ) :
    ∃ h ∈ κ.ker, ∃ q ∈ (zpowers γ).topologicalClosure, h * q = g := by
  set Q := (zpowers γ).topologicalClosure with hQ
  have h_closed : IsClosed (↑(κ.ker ⊔ Q) : Set Γ) := by
    rw [normal_mul]
    exact h_ker.mul_right_of_isCompact (isClosed_topologicalClosure _).isCompact
  have h_top : κ.ker ⊔ Q = ⊤ :=
    hγ _ h_closed le_sup_left (mem_sup_right (le_topologicalClosure _ (mem_zpowers γ)))
  exact mem_sup_of_normal_left.1 (h_top.ge (mem_top g))

/-- `κ(γ)^a - 1` divides `κ(g)^a - 1` for every `g`. -/
lemma MonoidHom.IsGeneratorModKer.pow_sub_one_dvd {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] {κ : Γ →* ℤ_[ℓ]ˣ} {γ : Γ} (hγ : κ.IsGeneratorModKer γ)
    (hκ : Continuous κ) (a : ℕ) (g : Γ) : (κ γ ^ a).val - 1 ∣ (κ g ^ a).val - 1 := by
  set d : ℤ_[ℓ] := (κ γ ^ a).val - 1 with hd
  -- the `x` with `κ(x)^a ≡ 1 (mod d)` form a closed subgroup
  let S : Subgroup Γ :=
    { carrier := {x | d ∣ (κ x ^ a).val - 1}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        have : (κ (x * y) ^ a).val - 1 =
            (κ x ^ a).val * ((κ y ^ a).val - 1) + ((κ x ^ a).val - 1) := by
          rw [map_mul, mul_pow, Units.val_mul]; ring
        change d ∣ _
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_right hy _) hx
      inv_mem' := by
        intro x hx
        have : (κ x⁻¹ ^ a).val - 1 = -((κ x ^ a)⁻¹.val) * ((κ x ^ a).val - 1) := by
          rw [map_inv, inv_pow, neg_mul, mul_sub, Units.inv_mul, mul_one, neg_sub]
        change d ∣ _
        rw [this]
        exact dvd_mul_of_dvd_right hx _ }
  have S_closed : IsClosed (S : Set Γ) := by
    have multiples : IsClosed (Set.range fun c : ℤ_[ℓ] ↦ d * c) :=
      (isCompact_range (continuous_const.mul continuous_id)).isClosed
    have cont : Continuous fun x ↦ (κ x ^ a).val - 1 :=
      (Units.continuous_val.comp (hκ.pow a)).sub continuous_const
    have : (S : Set Γ) = (fun x ↦ (κ x ^ a).val - 1) ⁻¹' Set.range fun c : ℤ_[ℓ] ↦ d * c :=
      Set.ext fun x ↦ ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
    rw [this]
    exact multiples.preimage cont
  have ker_le : κ.ker ≤ S := fun x hx ↦ by
    change d ∣ _
    simp [MonoidHom.mem_ker.1 hx]
  have h_top : S = ⊤ := hγ S S_closed ker_le (dvd_refl d)
  exact h_top.ge (mem_top g)

/-- A compact group has a generator modulo the kernel of a continuous character with values in
`1 + 4ℤ_ℓ`. -/
lemma New.Selmer.exists_isGeneratorModKer {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
    {κ : Γ →* ℤ_[ℓ]ˣ} (hκ : Continuous κ) (hκ_four : ∀ g : Γ, 4 ∣ (κ g).val - 1) :
    ∃ γ : Γ, κ.IsGeneratorModKer γ := by
  obtain ⟨γ, hγ⟩ := exists_generator_all_levels hκ hκ_four
  refine ⟨γ, fun S S_closed S_ker hγS ↦ (eq_top_iff' S).2 fun g ↦ ?_⟩
  -- elements of `S` matching `g` modulo `ℓ^(k+2)`: nonempty, closed, nested
  set F : ℕ → Set Γ := fun k ↦ (S : Set Γ) ∩ {x | residueChar κ k x = residueChar κ k g} with hF
  have closed : ∀ k, IsClosed (F k) := fun k ↦
    S_closed.inter (isOpen_compl_iff.1
      (isLocallyConstant_residueChar hκ k {residueChar κ k g}ᶜ))
  have nested : ∀ k, F (k + 1) ⊆ F k := by
    rintro k x ⟨hxS, hx⟩
    refine ⟨hxS, ?_⟩
    change residueChar κ k x = residueChar κ k g
    rw [← castHom_residueChar κ k x, ← castHom_residueChar κ k g,
      show residueChar κ (k + 1) x = residueChar κ (k + 1) g from hx]
  have nonempty : ∀ k, (F k).Nonempty := by
    intro k
    obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (hγ k g)
    exact ⟨γ ^ m, S.zpow_mem hγS m, show residueChar κ k (γ ^ m) = _ by rw [map_zpow, hm]⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F nested
    nonempty (closed 0).isCompact closed
  rw [Set.mem_iInter] at hx
  have : κ (x⁻¹ * g) = 1 := eq_one_of_residueChar κ _ fun k ↦ by
    rw [map_mul, map_inv, show residueChar κ k x = residueChar κ k g from (hx k).2, inv_mul_cancel]
  simpa using S.mul_mem (hx 0).1 (S_ker (MonoidHom.mem_ker.2 this))

end ProcyclicImage
