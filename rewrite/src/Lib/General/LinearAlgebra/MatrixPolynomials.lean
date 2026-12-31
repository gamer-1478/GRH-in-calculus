import Lib.GaloisRep.BaseChange.Defs

/-!
# Polynomials evaluated at explicit matrices

`q(Y) = ∑ qᵢ Yⁱ` as a finite sum of matrix powers. Every statement about `q(Y)` is proved from this
sum, from explicit factorisations such as `Xⁱ - Yⁱ = (∑ Xʲ Yⁱ⁻¹⁻ʲ)(X - Y)`, and from
Cayley–Hamilton.
-/

/-! ## A nonvanishing minor of the matrix of variables -/

section LetterMinor

open Matrix MvPolynomial

variable {Φ : Type*} {l : Type*} {n n' : Type*} [Fintype l] [DecidableEq l]

/-- The minor of the matrix of variables attached to `τ`, rows `i` and columns `j`. -/
noncomputable def New.Rows.variableMinor (τ : Φ) (i : l → n') (j : l → n) :
    MvPolynomial (Φ × n' × n) ℂ :=
  (of fun a b : l ↦ (X (τ, i a, j b) : MvPolynomial (Φ × n' × n) ℂ)).det

/-- Evaluate at the point that puts `1` on the chosen diagonal and `0` elsewhere: the value is
`det 1`. -/
@[simp↓]
lemma New.Rows.variableMinor_ne_zero (τ : Φ) (i : l → n') (j : l → n) (hi : i.Injective)
    (hj : j.Injective) : variableMinor τ i j ≠ 0 := by
  classical
  let pt : Φ × n' × n → ℂ := fun v ↦ if ∃ a, v.2.1 = i a ∧ v.2.2 = j a then 1 else 0
  have h_mat : (eval pt).mapMatrix (of fun a b : l ↦ (X (τ, i a, j b) :
      MvPolynomial (Φ × n' × n) ℂ)) = 1 := by
    ext a b
    have h_iff : (∃ c, i a = i c ∧ j b = j c) ↔ a = b :=
      ⟨fun ⟨c, h1, h2⟩ ↦ (hi h1).trans (hj h2).symm, fun h ↦ ⟨a, rfl, by rw [h]⟩⟩
    simp [pt, h_iff, one_apply]
  intro h
  have h_eval := congrArg (eval pt) h
  rw [variableMinor, RingHom.map_det, h_mat, det_one, map_zero] at h_eval
  exact one_ne_zero h_eval

end LetterMinor

/-! ## Trace forms, free integers and vanishing minors -/

section TraceFormDefs

open Matrix

variable {k G n : Type} [Field k] [Group G] [Fintype n] [DecidableEq n]

/-- The trace form is non-degenerate on the span of the matrices `r g`. -/
def New.IsTraceNondeg (r : G →* GL n k) : Prop :=
  ∀ x ∈ Submodule.span k (Set.range fun g : G ↦ (r g : Matrix n n k)),
    (∀ g : G, (x * r g).trace = 0) → x = 0

/-- Short sums of the integers `e i` determine the multiplicities. -/
def New.HasNoSmallRelations {n : ℕ} (e : Fin n → ℤ) : Prop :=
  ∀ d : ℕ, d ≤ (n + 1) ^ 2 → {α : Fin n →₀ ℕ | Finsupp.degree α = d}.InjOn (Finsupp.weight e)

/-- Functions are dependent iff all their evaluation determinants vanish: if independent, the value
vectors `(v j x)ⱼ` span `kⁿ`, so some `n` of them form a basis and give a nonzero determinant. -/
lemma New.det_eval_eq_zero_iff_not_linearIndependent {X : Type*} {v : n → X → k} :
    (∀ x : n → X, det (of (flip v ∘ x)) = 0) ↔ ¬LinearIndependent k v := by
  constructor
  · intro h_det h_indep
    have h_span : Submodule.span k (Set.range (flip v)) = ⊤ :=
      span_flip_eq_top_iff_linearIndependent.2 h_indep
    obtain ⟨s, hs_sub, hs_span, hs_indep⟩ := exists_linearIndependent k (Set.range (flip v))
    let B : Module.Basis s k (n → k) := Module.Basis.mk hs_indep
      (by rw [Subtype.range_coe, hs_span, h_span])
    let e : n ≃ s := (Pi.basisFun k n).indexEquiv B
    have h_pt (i : n) : ∃ x : X, flip v x = (e i : n → k) := hs_sub (e i).2
    choose x hx using h_pt
    have h_rows : LinearIndependent k (of (flip v ∘ x)).row := by
      have h_eq : (of (flip v ∘ x)).row = fun i ↦ (e i : n → k) := funext hx
      rw [h_eq]
      exact hs_indep.comp e e.injective
    have h_unit := (isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 h_rows)
    exact h_unit.ne_zero (h_det x)
  · intro h_dep x
    obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h_dep
    refine exists_mulVec_eq_zero_iff.1 ⟨c, fun h ↦ hi (congrFun h i), funext fun a ↦ ?_⟩
    have h_at := congrFun hc (x a)
    simpa [mulVec, dotProduct, flip, mul_comm] using h_at

end TraceFormDefs

/-! ## Polynomials evaluated at matrices, fixed matrices and twisted norms -/

namespace New

open Matrix Polynomial GeneralLinearGroup Finset Algebra

variable {R S n m : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] {σ : S →+* S}
  [Fintype m] {ψ : R →+* S} {c : Matrix m n R} {x Y : Matrix n n R}

lemma star_aeval {A : Type*} [StarRing R] [Ring A] [StarRing A] [Algebra R A] [StarModule R A]
    (x : A) (q : R[X]) : star (aeval x q) = aeval (star x) (q.map (starRingEnd R)) := by
  have hN : (q.map (starRingEnd R)).natDegree < q.natDegree + 1 :=
    Nat.lt_succ_of_le natDegree_map_le
  rw [aeval_eq_sum_range, aeval_eq_sum_range' hN, star_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [star_smul, star_pow, coeff_map, starRingEnd_apply]

lemma map_aeval_matrix (ψ : R →+* S) (Y : Matrix n n R) (z : R[X]) :
    (aeval Y z).map ψ = aeval (Y.map ψ) (z.map ψ) := by
  have hN : (z.map ψ).natDegree < z.natDegree + 1 := Nat.lt_succ_of_le natDegree_map_le
  rw [aeval_eq_sum_range, aeval_eq_sum_range' hN, ← RingHom.mapMatrix_apply, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h_pow : (Y ^ i).map ψ = Y.map ψ ^ i := map_pow ψ.mapMatrix Y i
  rw [coeff_map, RingHom.mapMatrix_apply, ← h_pow]
  ext a b
  simp

lemma twistedNorm_map_eq_prod {σ : R →+* R} (p : ℕ) (z : R[X]) :
    twistedNorm (Polynomial.map σ) p z = ∏ i ∈ range p, z.map (σ ^ i) := by
  have h_iter (i : ℕ) : (Polynomial.map σ)^[i] z = z.map (σ ^ i) := by
    induction i with
    | zero => simp [RingHom.one_def]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, Polynomial.map_map, pow_succ', RingHom.mul_def]
  induction p with
  | zero => simp [twistedNorm]
  | succ p ih => rw [twistedNorm_succ, prod_range_succ, ih, h_iter]

/-- `c x = y c` passes to powers, hence to polynomials. -/
lemma aeval_semiconj [DecidableEq m] {y : Matrix m m R} (h_semiconj : c * x = y * c) (q : R[X]) :
    c * aeval x q = aeval y q * c := by
  have h_pow (i : ℕ) : c * x ^ i = y ^ i * c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h_semiconj, ← Matrix.mul_assoc,
        ← pow_succ]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, h_pow]

lemma commute_conjTranspose_aeval [StarRing R] (x : Matrix n n R) [IsStarNormal x] {w z : R[X]} :
    Commute (aeval x w)ᴴ (aeval x z) := by
  have h_adj : (aeval x w)ᴴ = aeval xᴴ (w.map (starRingEnd R)) := star_aeval x w
  have h_norm : Commute xᴴ x := star_comm_self' x
  rw [h_adj, aeval_eq_sum_range, aeval_eq_sum_range]
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ?_
  exact ((h_norm.pow_pow i j).smul_left _).smul_right _

/-- `q(X)·1 - q(Y) = (X·1 - Y)·Q`, with `Q` the sum of the geometric-series quotients; take
determinants. -/
lemma charpoly_dvd_charpoly_aeval_comp (q : R[X]) : Y.charpoly ∣ (aeval Y q).charpoly.comp q := by
  set A : Matrix n n R[X] := scalar n X with hA
  set B : Matrix n n R[X] := Y.map C with hB
  have h_comm : Commute A B := scalar_commute X (fun _ ↦ Commute.all _ _) B
  set Q : Matrix n n R[X] := ∑ i ∈ range (q.natDegree + 1),
    scalar n (C (q.coeff i)) * ∑ j ∈ range i, A ^ j * B ^ (i - 1 - j) with hQ
  have h_q : scalar n q = ∑ i ∈ range (q.natDegree + 1), scalar n (C (q.coeff i)) * A ^ i := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
    rw [map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [map_mul, map_pow]
  have h_qY : (aeval Y q).map C =
      ∑ i ∈ range (q.natDegree + 1), scalar n (C (q.coeff i)) * B ^ i := by
    rw [aeval_eq_sum_range, ← RingHom.mapMatrix_apply, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have h_pow : (Y ^ i).map C = B ^ i := map_pow (C : R →+* R[X]).mapMatrix Y i
    rw [RingHom.mapMatrix_apply, ← h_pow]
    ext a b
    simp [scalar_apply, diagonal_mul]
  have h_fac : scalar n q - (aeval Y q).map C = Q * (A - B) := by
    rw [h_q, h_qY, ← sum_sub_distrib, hQ, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_assoc, h_comm.geom_sum₂_mul i, Matrix.mul_sub]
  have h_char : A - B = charmatrix Y := rfl
  have h_det : det (scalar n q - (aeval Y q).map C) = (aeval Y q).charpoly.comp q := by
    change _ = (compRingHom q) (charmatrix (aeval Y q)).det
    rw [RingHom.map_det]
    congr 1
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [charmatrix_apply_eq, scalar_apply]
    · simp [charmatrix_apply_ne _ _ _ hab, scalar_apply, hab]
  rw [← h_det, h_fac, det_mul, h_char]
  exact dvd_mul_left _ _

/-- `z(Y)` is invertible iff `z` is coprime to the characteristic polynomial; in one direction the
Bézout coefficients are written down from the characteristic polynomial of `z(Y)`. -/
lemma isUnit_aeval_iff_isCoprime {z : R[X]} : IsUnit (aeval Y z) ↔ IsCoprime Y.charpoly z := by
  constructor
  · intro h_unit
    set q : R[X] := (aeval Y z).charpoly with hq
    have h0 : IsUnit (q.coeff 0) := by
      rw [isUnit_iff_isUnit_det, det_eq_sign_charpoly_coeff] at h_unit
      exact isUnit_of_mul_isUnit_right h_unit
    obtain ⟨s, hs⟩ : Y.charpoly ∣ q.comp z := charpoly_dvd_charpoly_aeval_comp z
    have h_split : q.comp z = z * q.divX.comp z + C (q.coeff 0) := by
      conv_lhs => rw [← q.X_mul_divX_add]
      rw [add_comp, mul_comp, X_comp, C_comp]
    obtain ⟨u, hu⟩ := h0
    have h_inv : C (↑u⁻¹ : R) * C (q.coeff 0) = 1 := by
      rw [← C_mul, ← hu, Units.inv_mul, C_1]
    refine ⟨C (↑u⁻¹ : R) * s, -(C (↑u⁻¹ : R) * q.divX.comp z), ?_⟩
    linear_combination h_inv + C (↑u⁻¹ : R) * h_split - C (↑u⁻¹ : R) * hs
  · rintro ⟨a, b, hab⟩
    have h := congrArg (aeval Y) hab
    rw [map_add, map_mul, map_mul, aeval_self_charpoly, mul_zero, zero_add, map_one] at h
    exact IsUnit.of_mul_eq_one_right (aeval Y b) h

/-- A `σ`-fixed invertible matrix lifts: lift its entries and those of its inverse. -/
lemma exists_gl_map_eq_of_fixed (hψ_inj : Function.Injective ψ)
    (h_fixed : ∀ x : S, σ x = x → x ∈ ψ.range) {g : GL n S} (hg : g.map σ = g) :
    ∃ k : GL n R, GeneralLinearGroup.map ψ k = g := by
  have h_val (i j : n) : σ (g.val i j) = g.val i j :=
    congrArg (fun u : GL n S ↦ u.val i j) hg
  have h_inv (i j : n) : σ (g⁻¹.val i j) = g⁻¹.val i j := by
    have h : (g⁻¹).map σ = g⁻¹ := by rw [map_inv, hg]
    exact congrArg (fun u : GL n S ↦ u.val i j) h
  choose a ha using fun i j ↦ h_fixed _ (h_val i j)
  choose b hb using fun i j ↦ h_fixed _ (h_inv i j)
  have hA : (of a).map ψ = g.val := Matrix.ext ha
  have hB : (of b).map ψ = g⁻¹.val := Matrix.ext hb
  have h_one : of a * of b = 1 := by
    refine Matrix.map_injective hψ_inj ?_
    change (of a * of b).map ψ = (1 : Matrix n n R).map ψ
    rw [Matrix.map_mul, hA, hB, g.mul_inv, Matrix.map_one ψ ψ.map_zero ψ.map_one]
  exact ⟨.mkOfMulEqOne _ _ h_one, Units.ext hA⟩

/-- Twisted norms of diagonal matrices are computed entry by entry. -/
@[simp]
lemma twistedNorm_diagGL {σ : R →+* R} (d : n → Rˣ) (p : ℕ) :
    ((twistedNorm (GeneralLinearGroup.map σ) p (diagGL d) : GL n R) : Matrix n n R) =
      diagonal fun i : n ↦ ∏ l ∈ range p, (σ ^ l) (d i : R) := by
  have h_iter (l : ℕ) : (((GeneralLinearGroup.map σ)^[l] (diagGL d) : GL n R) : Matrix n n R) =
      diagonal fun i ↦ (σ ^ l) (d i : R) := by
    induction l with
    | zero => simp [RingHom.one_def, coe_diagGL]
    | succ l ih =>
      rw [Function.iterate_succ_apply', GeneralLinearGroup.val_map_apply, ih,
        diagonal_map (map_zero σ)]
      congr 1
      funext i
      rw [pow_succ', RingHom.mul_def]
      rfl
  induction p with
  | zero => simp [twistedNorm]
  | succ p ih =>
    rw [twistedNorm_succ, Units.val_mul, ih, h_iter, diagonal_mul_diagonal]
    simp only [prod_range_succ]

end New
