import Lib.Adelic.Unitary.Defs

/-!
# Twisted norms, matching pairs and base change on adelic unitary groups

Model. The twisted norm `δ · τδ ⋯ τ^(p-1)δ` is the transfer matrix of `p` steps of the affine
recursion `x ↦ δ · τ x`: `(x ↦ δ · τ x)^[p] x = twistedNorm τ p δ · τ^[p] x`
(`New.iterate_mul_map`). Twisted conjugation of `δ` is a change of the coordinate `x`. Matching of
test functions is a list of pointwise identities between matrices and polynomials in matrices.
-/

namespace New

/-! ## Twisted norms, tame actions and profinite rings -/

section TwistedNorm

variable {G R n M Γ : Type*} [Group G] [Monoid M] [Monoid Γ] [CommRing R] [Fintype n]
  [DecidableEq n] (τ : M →* M) (σ : R →+* R) (p : ℕ) [StarRing R]

/-- The twisted norm `δ · τ(δ) ⋯ τ^{p−1}(δ)`, the ordered product of the first `p` iterates. -/
@[local simp]
def twistedNorm (τ : M → M) (p : ℕ) (δ : M) : M := ((List.range p).map fun i ↦ τ^[i] δ).prod

lemma twistedNorm_succ (τ : M → M) (p : ℕ) (δ : M) :
    twistedNorm τ (p + 1) δ = twistedNorm τ p δ * τ^[p] δ := by
  unfold twistedNorm
  rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]

/-- Transfer matrix of the recursion `x ↦ δ · τ x`: after `p` steps the state is
`twistedNorm τ p δ · τ^[p] x`. -/
lemma iterate_mul_map (τ : M →* M) (δ : M) (p : ℕ) :
    ∀ x : M, (fun y : M ↦ δ * τ y)^[p] x = twistedNorm τ p δ * τ^[p] x := by
  induction p with
  | zero => intro x; simp [twistedNorm]
  | succ p ih =>
    intro x
    rw [Function.iterate_succ_apply, ih, twistedNorm_succ, iterate_map_mul,
      ← Function.iterate_succ_apply, mul_assoc]

/-- The ring endomorphism `σ` acts tamely at level `m`: (a) `σ m = m`; (b) some `e` has trace
`∑ i < p, (σ ^ i) e` congruent to `1` modulo `m`; (c) `σ ^ p = 1`; (d) `0 < p`; (e) for `0 < i < p`,
every prime ideal `P` modulo which `σ ^ i` is the identity contains `m`, so there is no inertia at
the primes that do not contain `m`. -/
def IsTameAtLevel (m : R) : Prop :=
  σ m = m ∧
  (∃ e : R, m ∣ ∑ i ∈ Finset.range p, (σ ^ i) e - 1) ∧
  σ ^ p = 1 ∧ 0 < p ∧
  ∀ i ∈ Set.Ioo 0 p, ∀ (P : Ideal R) [Ideal.IsPrime P], (∀ x : R, (σ ^ i) x - x ∈ P) → m ∈ P

/-- A form of profiniteness that allows passing to the limit. Every sequence `x` has exactly one `L`
such that, for each natural number `M ≠ 0`, `M` divides `x N - L` for all `N` in a set of the
hyperfilter (a fixed ultrafilter on `ℕ` that contains the cofinite sets). For the topology given by
the ideals `(M)`, existence of `L` is a form of compactness and uniqueness says that only `0` is
divisible by every `M ≠ 0`. -/
def IsProfiniteRing (R : Type*) [CommRing R] : Prop :=
  ∀ x : ℕ → R, ∃! L : R, ∀ M ≠ (0 : ℕ), ∀ᶠ N : ℕ in Filter.hyperfilter ℕ, Nat.cast M ∣ x N - L

/-- The endomorphism of the unitary group `{g : gᴴ g = 1}` over `R` given by applying entrywise a
ring endomorphism `σ` commuting with the involution. -/
noncomputable abbrev U.mapEnd {σ : R →+* R} (hσ : ∀ x : R, σ (star x) = star (σ x)) :
    U (1 : Matrix n n R) →* U (1 : Matrix n n R) :=
  map σ hσ (one_map_ringHom σ)

/-- Conjugating the step `x ↦ δ · τ x` by the coordinate change `x ↦ y · x` turns `δ` into
`y⁻¹ δ τy`; if `τ^[p] y = y` the `p`-step transfer matrices are conjugate by `y`. -/
lemma twistedNorm_conj (τ : G →* G) (p : ℕ) {y : G} (hy : τ^[p] y = y) (δ : G) :
    twistedNorm τ p (y⁻¹ * δ * τ y) = y⁻¹ * twistedNorm τ p δ * y := by
  have h_change : Function.Semiconj (fun x : G ↦ y * x)
      (fun x : G ↦ y⁻¹ * δ * τ y * τ x) (fun x : G ↦ δ * τ x) := fun x ↦ by
    simp [mul_assoc]
  have h_orbit := h_change.iterate_right p 1
  simp only [iterate_mul_map, mul_one, iterate_map_one, hy] at h_orbit
  rw [mul_assoc y⁻¹ (twistedNorm τ p δ), ← h_orbit, inv_mul_cancel_left]

/-- A subset closed under `τ` and multiplication contains all transfer matrices of its elements. -/
lemma twistedNorm_mem {K : Subgroup G} (τ : G → G) (p : ℕ) (hK : ∀ k ∈ K, τ k ∈ K) {δ : G}
    (hδ : δ ∈ K) : twistedNorm τ p δ ∈ K := by
  induction p with
  | zero => exact K.one_mem
  | succ p ih =>
    rw [twistedNorm_succ]
    exact K.mul_mem ih (Set.MapsTo.iterate (s := (K : Set G)) hK p hδ)

/-- An intertwining monoid homomorphism carries twisted norms to twisted norms. -/
lemma map_twistedNorm {σ : M → M} {τ : Γ → Γ} (e : Γ →* M)
    (h_comm : ∀ δ : Γ, e (τ δ) = σ (e δ)) (p : ℕ) :
    ∀ δ : Γ, e (twistedNorm τ p δ) = twistedNorm σ p (e δ) := by
  intro δ
  induction p with
  | zero => exact e.map_one
  | succ p ih =>
    have h_letter : e (τ^[p] δ) = σ^[p] (e δ) := Function.Semiconj.iterate_right h_comm p δ
    rw [twistedNorm_succ, twistedNorm_succ, e.map_mul, ih, h_letter]

/-- The first step of the recursion can be split off instead of the last. -/
lemma twistedNorm_succ' (δ : M) : twistedNorm τ (p + 1) δ = δ * τ (twistedNorm τ p δ) := by
  have h_orbit (k : ℕ) : (fun y : M ↦ δ * τ y)^[k] 1 = twistedNorm τ k δ := by
    rw [iterate_mul_map, iterate_map_one, mul_one]
  rw [← h_orbit, ← h_orbit, Function.iterate_succ_apply']

end TwistedNorm

/-!
## Matching pairs and split cocycles

This section states when test functions on a set `A` (a unitary group over the base, mapped by `j`)
and on the unitary group over `R` match in base change. Here `σ` is a ring endomorphism of `R` that
commutes with `star`. `New.U.mapEnd h` is the action of `σ` on the unitary group, `New.twistedNorm`
is the twisted norm of length `q`, and `u : R` selects the places concerned. "The support of `u`"
means where `u` is `1`, as for an idempotent, though nothing here assumes `u * u = u`. The
conditions multiply by `u` or by `1 - u`.
-/

section MatchingPairDefs

open Matrix U Function

variable {R n A : Type*} [CommRing R] [Fintype n] [DecidableEq n] {σ : R →+* R} [StarRing R]
  (h : ∀ (x : R), σ (star x) = star (σ x)) (q : ℕ) (u : R) (D : Subgroup Rˣ)
  (γ : U (1 : Matrix n n R)) (P z : Polynomial R) (j : A → U (1 : Matrix n n R))
  (K : Subgroup (U (1 : Matrix n n R)))

/-- The relation `a * z(γ)ᴴ = z(γ)` between a matrix `a`, a polynomial `z` and a unitary `γ`, where
`z(γ)` is `z` evaluated at the matrix `γ.val.val` of `γ` and `ᴴ` is the conjugate transpose.
When `z(γ)ᴴ` is invertible it says `a = z(γ) * (z(γ)ᴴ)⁻¹`. -/
abbrev IsRootQuotient (a : Matrix n n R) : Prop := a * (z.aeval γ.val.val)ᴴ = z.aeval ↑γ

variable (n σ) in
/-- `z` is a root for `P` on the support of `u`: `(1 - u) • z = (1 - u) • 1`, and if some unitary
`γ` has characteristic polynomial `P`, then (a) `det z(A)` is the value of a unit in `D` for every
square matrix `A` with `P(A) = 0`, and (b) `(1 + u • (γ - 1)) * (N z)(γ)ᴴ = (N z)(γ)` for every
such `γ`, where `N z` is the product of the `q` conjugates of `z` under `σ`. The matrix in (b) is
`γ` on the support of `u` and `1` off it. -/
def IsNormRoot : Prop :=
  (1 - u) • z = (1 - u) • 1 ∧
  ∀ γ : U (1 : Matrix n n R), γ.val.val.charpoly = P →
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) R), P.aeval A = 0 →
      (z.aeval A).det ∈ D.toSubmonoid.map (Units.coeHom R)) ∧
    IsRootQuotient γ (twistedNorm (Polynomial.map σ) q z) (1 + u • (γ - 1))

/-- `f` and `φ` match, with `Nm = twistedNorm (mapEnd h) q`: `φ` is invariant under
`δ ↦ k⁻¹ * δ * σ(k)` for `k ∈ K`, and each `σ`-fixed characteristic polynomial `P` of some `j g`
with `f g ≠ 0` or some `Nm δ` with `φ δ ≠ 0` has a root `z` (`New.IsNormRoot`) such that every
unitary `a` with `a * (u • z)(γ)ᴴ = (u • z)(γ)`, for `γ` of characteristic polynomial `P`, has
`f g = φ a` when `j g = γ = Nm a`, and `a⁻¹ * δ ∈ K` when `Nm δ = γ` and `φ δ ≠ 0`. -/
def IsMatchingPair (f : A → ℂ) (φ : U (1 : Matrix n n R) → ℂ) : Prop :=
  (∀ k ∈ K, ∀ δ : U 1, φ (k⁻¹ * δ * mapEnd h k) = φ δ) ∧
  ∀ P ∈ (·.val.val.charpoly) '' (j '' support f ∪ twistedNorm (mapEnd h) q '' support φ),
    P.map σ = P → ∃ z : Polynomial R,
    IsNormRoot n σ q u D P z ∧
    ∀ γ a : U (1 : Matrix n n R), γ.val.val.charpoly = P →
      IsRootQuotient γ (u • z) a.val →
      (∀ g : A, j g = γ → twistedNorm (mapEnd h) q a = γ → f g = φ a) ∧
      ∀ δ : U (1 : Matrix n n R), twistedNorm (mapEnd h) q δ = γ → φ δ ≠ 0 → a⁻¹ * δ ∈ K

/-- The cocycles in `K` split on the support of `u`: every `s ∈ K` whose twisted norm of length `q`
under `τ` is `1` has some `t ∈ K` with `(1 - u) • t = (1 - u) • 1` (`t` is `1` off the support of
`u`) and `u • (t⁻¹ * s * τ t) = u • 1` (on the support of `u`, `s = t * (τ t)⁻¹`). Here `.val.val`
is the matrix of an element of the unitary group. -/
def CocyclesSplit (τ : U (1 : Matrix n n R) → U (1 : Matrix n n R)) : Prop :=
  ∀ s ∈ K, twistedNorm τ q s = 1 → ∃ t ∈ K,
    (1 - u) • t.val.val = (1 - u) • 1 ∧ u • (t⁻¹ * s * τ t).val.val = u • 1

end MatchingPairDefs

/-! ## Base change and Galois action on finite adelic points -/

section BaseChangePoints

open Nat Function NumberField

variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : Type*} [Fintype n] [DecidableEq n] (σ : Gal(E'/E))

omit [NumberField E] [NumberField E'] [IsCMField E'] in
/-- `σ ∈ Gal(E'/E)` fixes `E`, so it moves a place of `E'` within the fibre over `E`. -/
@[simp]
lemma below_comap (u : FinPlace E') : (u.comap σ : FinPlace E').below E = u.below E := by
  have h_fix : (σ : E' →+* E').comp (algebraMap E E') = algebraMap E E' := RingHom.ext σ.commutes
  exact (congrArg u.comap h_fix :
    u.comap ((σ : E' →+* E').comp (algebraMap E E')) = u.comap (algebraMap E E'))

omit [IsCMField E'] in
/-- In prime degree `q`, the powers `σ ^ i`, `i < q`, of any `σ ≠ 1` list the Galois group. -/
lemma bijective_pow_of_ne_one_of_prime_finrank [IsGalois E E']
    [h : Fact (Module.finrank E E').Prime] {σ : Gal(E'/E)} (hσ : σ ≠ 1) :
    Bijective fun i : Fin (Module.finrank E E') ↦ σ ^ (i : ℕ) := by
  have h_card : Nat.card Gal(E'/E) = Module.finrank E E' := IsGalois.card_aut_eq_finrank E E'
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨fun g ↦ ?_, by rw [Nat.card_fin, h_card]⟩
  -- every `g` is a power of `σ`, and the exponent can be taken modulo `q`
  obtain ⟨k, rfl⟩ := mem_powers_of_prime_card h_card (g' := g) hσ
  have h_one : σ ^ Module.finrank E E' = 1 := by rw [← h_card]; exact pow_card_eq_one'
  exact ⟨⟨k % Module.finrank E E', Nat.mod_lt _ h.out.pos⟩, (pow_eq_pow_mod k h_one).symm⟩

/-- The homomorphism from the finite adelic unitary group over E to the one over E' induced by
the inclusion of finite adeles. -/
noncomputable def baseChangeGf [IsCMField E] : Gf E n →* Gf E' n :=
  U.map (adeleMap (algebraMap E E')) (adeleMap_star (algebraMap E E'))
    (one_map_ringHom (adeleMap (algebraMap E E')))

/-- The action of σ in Gal(E'/E) on the finite adelic unitary group over E', entry by entry. -/
noncomputable abbrev galoisGf : Gf E' n →* Gf E' n := U.mapEnd (adeleMap_star σ)

end BaseChangePoints

end New
