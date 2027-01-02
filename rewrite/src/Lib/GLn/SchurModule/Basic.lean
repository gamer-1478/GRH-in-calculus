import Lib.Base

/-!
# Semi-invariant polynomials, minors, the Fock form, Schur and Gram matrices

Variables `X (a, i)` form an array `y` with rows `a` and columns `i : ℕ`. A *semi-invariant* is a
polynomial that is unchanged by column shears and is multiplied by a power under the stretching of
a column (`New.nabla`, checked over all algebras). A minor is a signed volume of the projection of
`h` column vectors on `h` coordinates. The Fock form `⟨p, q⟩ = p(∂) q(0) = ∑ α! p_α q_α` makes the
monomials orthogonal; the adjoint of a linear substitution is the substitution by the transpose,
which is the chain rule. The Schur matrix is the matrix of `f ↦ f(z y)` in a basis of products of
minors, and the Gram matrix is the coefficient matrix of the kernel `New.weylKernel`.
-/

noncomputable section

section Defs

open MvPolynomial Module Finset Matrix Nat Sigma Finsupp Fintype Function

namespace New

variable {σ Φ m R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  (n n' : Φ → Type) [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] (c : m → Φ) (N e : Φ → ℕ)
  (κ : Φ → ℕ → ℕ) (τ : Φ)

/-- For a row colouring `c` and arrays `b` and `y`, the array `y b` has `(a, j)` entry
`Σ_{i≤j} y(a,i) b(c(a),i,j)`; here `x = (a, j)`. It uses the upper triangular part of `b` at the
colour of `a`. -/
def borelMul (b : Φ × ℕ × ℕ → R) (y : m × ℕ → R) (x : m × ℕ) : R :=
  ∑ i ∈ range (x.snd + 1), y (x.fst, i) * b (c x.fst, i, x.snd)

/-- For bounds `N` and column multiplicities `κ` (`κ τ h` columns of height `h` at `τ`, for
`h < N τ`), the finitely supported weight whose value at `(τ, i)`, columns numbered from 0, is the
sum of `κ τ h` over `i < h < N τ`. -/
def diagramWeight : Φ × ℕ →₀ ℕ :=
  ∑ τ : Φ, ∑ h ∈ range (N τ), κ τ h • ∑ i ∈ range h, Finsupp.single (τ, i) 1

variable (m R)

/-! ### Polynomial arrays, the Fock pairing, minors, semi-invariants and fillings -/

/-- Polynomials over `R` in an array of variables `X (a, i)`, with rows `a : m` and columns
`i : ℕ`. -/
abbrev MatrixPoly : Type := MvPolynomial (m × ℕ) R

/-- The type of fillings assigning, for each height h<N, to each of k(h) columns an h-tuple of
elements of m, with no ordering condition. -/
abbrev Tableau (N : ℕ) (k : ℕ → ℕ) : Type := ∀ h : Fin N, Fin (k h) → Fin h → m

variable {m} {h N : ℕ} {k : ℕ → ℕ}

/-- The pairing `P(∂) F (0)` of a polynomial `P` with a power series `F`: the sum over exponents
`d` of `d!` times the two `d`-th coefficients. -/
def jet : MvPolynomial σ R →ₗ[R] MvPowerSeries σ R →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun P F ↦ P.coeff.sum fun d a ↦
      a * (d.prod fun (_k : σ) (j : ℕ) ↦ ((j ! : ℕ) : R)) * MvPowerSeries.coeff d F)
    (fun P Q F ↦ by
      simp only [AddMonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (by simp) (by intros; ring))
    (fun r P F ↦ by
      simp only [AddMonoidAlgebra.coeff_smul]
      rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
      exact Finsupp.sum_congr fun d _ ↦ by simp only [smul_eq_mul]; ring)
    (fun P F G ↦ by simp only [map_add, mul_add, Finsupp.sum_add])
    (fun r P F ↦ by
      rw [Finsupp.smul_sum]
      exact Finsupp.sum_congr fun d _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

/-- The bilinear form on polynomials ⟨P,Q⟩ = P(∂)Q(0), for which monomials are orthogonal and
⟨x^d,x^d⟩ = d!. -/
@[local simp]
def fockPairing : LinearMap.BilinForm R (MvPolynomial σ R) :=
  (jet R).compl₂ (coeToMvPowerSeries.algHom R).toLinearMap

/-- For an h-tuple I of rows, the polynomial determinant of the h×h matrix of variables in rows
I and the first h columns. -/
def minor (I : Fin h → m) : MatrixPoly m R := det (of fun a b ↦ X (I a, b))

/-- For a row colouring `c : m → Φ` and a weight `l`, the module of Borel semi-invariants: the
polynomials `f` with `f(y b) = ∏ b(τ, i, i) ^ l(τ, i) · f(y)` over every `R`-algebra, where only the
upper triangular part of `b` enters. So `f` is unchanged by column shears and scales by the `l`-th
powers under column stretchings. -/
def nabla (l : Φ × ℕ →₀ ℕ) : Submodule R (MatrixPoly m R) where
  carrier := {f | ∀ (S : Type) [CommRing S] [Algebra R S] (b : Φ × ℕ × ℕ → S) (y : m × ℕ → S),
    aeval (borelMul c b y) f =
      (l.prod fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.fst, p.snd, p.snd) ^ k) * aeval y f}
  add_mem' {f g} hf hg S _ _ b y := by rw [map_add, map_add, hf S b y, hg S b y, mul_add]
  zero_mem' S _ _ b y := by rw [map_zero, map_zero, mul_zero]
  smul_mem' r f hf S _ _ b y := by
    rw [map_smul, map_smul, hf S b y, mul_smul_comm]

/-- For a filling `T` with entries in `σ` and a map `e : σ → m` to the rows, the product over
the columns of `T` of the minors `New.minor` whose rows are the `e`-images of the column's
entries. -/
def tableauPoly (e : σ → m) (T : Tableau σ N k) : MatrixPoly m R :=
  ∏ h : Fin N, ∏ j : Fin (k h), minor (m := m) R (e ∘ T h j)

/-- For x in ℂ^N and l : ℕ → ℕ, the alternant det(x_i^{l(N−1−j)+j}), 0 ≤ i, j < N, if l(N) = 0,
and zero otherwise. -/
def GL.alternant (x : Fin N → ℂ) (l : ℕ → ℕ) : ℂ :=
  if l N = 0 then det (of fun i j ↦ x i ^ (l j.rev + j)) else 0

/-- The set `s` of fillings is a standard set, in two parts: (a) over every commutative ring the
minor products of `s` form a basis of the span of all minor products; (b) for every enumeration `e`
of the rows and every `x : m → ℂ`, `(Σ_{T∈s} x^T) a_0(x) = a_λ(x)`. Here `x^T` is the product of `x`
over the entries of `T`, `a` is the alternant `New.GL.alternant`, and `λ(i)` is the sum of `k(h)`
over `i < h < N`. -/
def IsTableauBasis (s : Finset (Tableau m N k)) : Prop :=
  -- (a) the minor products of `s` are a basis of the span of all minor products
  (∀ (R : Type) [CommRing R],
    let v (T : Tableau m N k) := tableauPoly R id T
    LinearIndepOn R v s ∧ ∀ T : Tableau m N k, v T ∈ Submodule.span R (v '' s)) ∧
  -- (b) the Weyl character formula, for every enumeration `e` of the rows
  ∀ (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ),
    (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) * GL.alternant (x ∘ e) 0 =
      GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h

/-- For a standard set `s` (`IsTableauBasis`), over every commutative ring `R` the minor products
`tableauPoly R id T`, `T ∈ s`, are linearly independent. -/
lemma IsTableauBasis.linearIndepOn {s : Finset (Tableau m N k)} (hs : IsTableauBasis s)
    (R : Type) [CommRing R] :
    LinearIndepOn R (tableauPoly R id) (s : Set (Tableau m N k)) :=
  (hs.left R).left

/-- For a standard set `s`, over every commutative ring `R` the minor product of every filling `T`
lies in the span of the minor products of the members of `s`. -/
lemma IsTableauBasis.mem_span {s : Finset (Tableau m N k)} (hs : IsTableauBasis s)
    (R : Type) [CommRing R] (T : Tableau m N k) :
    tableauPoly R id T ∈ Submodule.span R (tableauPoly R id '' (s : Set (Tableau m N k))) :=
  (hs.left R).right T

/-- The Weyl character formula for a standard set `s`: for every enumeration `e : Fin M ≃ m` of
the rows and every `x : m → ℂ`, `(Σ_{T ∈ s} x^T) a_0(x) = a_λ(x)`, where `x^T` is the product of
`x` over the entries of `T`, `a` is `New.GL.alternant` and `λ i` is the sum of `k h` over
`i < h < N`. -/
lemma IsTableauBasis.weyl_character_formula {s : Finset (Tableau m N k)} (hs : IsTableauBasis s)
    (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ) :
    (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) * GL.alternant (x ∘ e) 0 =
      GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h :=
  hs.right M e x

/-- A set `s` of fillings is a standard set if, over every commutative ring, its minor products are
linearly independent and span all minor products, and it satisfies the Weyl character formula. -/
lemma IsTableauBasis.of_linearIndepOn_of_mem_span_of_character {s : Finset (Tableau m N k)}
    (h_indep : ∀ (R : Type) [CommRing R],
      LinearIndepOn R (tableauPoly R id) (s : Set (Tableau m N k)))
    (h_span : ∀ (R : Type) [CommRing R] (T : Tableau m N k),
      tableauPoly R id T ∈ Submodule.span R (tableauPoly R id '' (s : Set (Tableau m N k))))
    (h_char : ∀ (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ),
      (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) *
          GL.alternant (x ∘ e) 0 =
        GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h) :
    IsTableauBasis s :=
  ⟨fun R _ ↦ ⟨h_indep R, h_span R⟩, h_char⟩

/-- The standard fillings: the members of a chosen finite set of fillings that satisfies
`IsTableauBasis` as soon as some set does. This is the case for a finite alphabet `m`
(`isTableauBasis_epsilon`). They need not be semistandard tableaux. -/
def BasisTableau (m : Type) [DecidableEq m] (N : ℕ) (k : ℕ → ℕ) : Type :=
  {T : Tableau m N k // T ∈ (Classical.epsilon IsTableauBasis : Finset (Tableau m N k))}
deriving Fintype, DecidableEq

/-- The number of elements of the finite row type n_τ at the place τ. -/
abbrev rankAt : ℕ := Fintype.card (n τ)

/-- The fixed enumeration of the rows of n_τ by 0,…,|n_τ|−1, as an equivalence of n_τ with `Fin`
|n_τ|. -/
abbrev GL.rowEquivFin : n τ ≃ Fin (Fintype.card (n τ)) := Fintype.equivFin (n τ)

/-- The type of families choosing, for each place τ, a filling in the chosen standard set with
rows n_τ, heights below |n_τ| and multiplicities κ_τ. It indexes the basis `nablaBasis` of
`nablaFamily`; the Weyl module over `R` is the dual, `WeylIndexFamily n κ → R` in the dual basis. -/
abbrev WeylIndexFamily : Type := ∀ τ : Φ, BasisTableau (n τ) (rankAt n τ) (κ τ)

/-- The type of families of chosen standard fillings over the places, in the case where the row
type is the same finite type n at every place. -/
abbrev WeylIndex (n : Type) [Fintype n] [DecidableEq n] (κ : Φ → ℕ → ℕ) :
    Type := WeylIndexFamily (fun _ : Φ ↦ n) κ

/-- The module of Borel semi-invariant polynomials in rows (τ,a), coloured by τ, whose weight is
the partition tuple built from κ using heights below |n_τ|. It is the span ∇ of the products of
minors, one for each column of the diagram (`span_fillingPoly`). -/
abbrev nablaFamily : Submodule R (MatrixPoly (Sigma n) R) :=
  nabla R (fst (β := n)) (diagramWeight (rankAt n) κ)

/-- For a family i of chosen standard fillings, the polynomial that is the product over places τ
of the minor product of i_τ in the rows of block τ. -/
def nablaBasis (i : WeylIndexFamily n κ) : MatrixPoly ((τ : Φ) × n τ) R :=
  ∏ τ : Φ, tableauPoly (m := Σ τ : Φ, n τ) R (Sigma.mk τ) (i τ).1

/-- The polynomial product over places τ and h<N_τ of the leading principal h×h minor of the
variables in block τ raised to κ_τ(h). -/
def highestPoly (N : Φ → ℕ) : MatrixPoly ((τ : Φ) × Fin (N τ)) R :=
  ∏ τ : Φ,
    tableauPoly R (Sigma.mk τ) (fun h _ ↦ Fin.castLE h.is_le' : Tableau (Fin (N τ)) (N τ) (κ τ))

/-- For exponents `e : Φ → ℕ`, the product over places τ of the determinant of the variables in
all rows of block τ (fixed enumeration) and the first |n_τ| columns, raised to `e τ`. -/
def detPow : MatrixPoly ((τ : Φ) × n τ) R :=
  ∏ τ : Φ, minor (m := Σ τ : Φ, n τ) R (fun a ↦ ⟨τ, (Fintype.equivFin (n τ)).symm a⟩) ^ e τ

/-- The generic tuple of square matrices: the `(a, b)` entry at `τ` is the variable
`X ⟨τ, a, b⟩`. -/
def GL.genericMatrixAt : Matrix (n τ) (n τ) (MvPolynomial ((τ : Φ) × n τ × n τ) R) :=
  of fun a b ↦ X (R := R) (σ := Σ τ : Φ, n τ × n τ) ⟨τ, a, b⟩

/-- The hook number: the integer ⟨f,f⟩ = f(∂)f(0), where f is the product of the leading
principal h×h minors raised to κ_τ(h), h<N_τ. -/
def hookNumber (N : Φ → ℕ) : ℤ := fockPairing ℤ (highestPoly ℤ κ N) (highestPoly ℤ κ N)

/-- The natural number κ_τ(|n_τ|) if |n_τ| < |n'_τ|, and 0 otherwise, as a function of the place
τ. Under `FitsRanks` and for |n_τ| > 0 it is the length of row number |n_τ|, counted from 1, of the
diagram with κ_τ(h) columns of height h < |n'_τ|. -/
def schurDetExp : ℕ := if rankAt n τ < rankAt n' τ then κ τ (rankAt n τ) else 0

/-- The condition, at every place τ, that |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for |n_τ| < h < |n'_τ|:
the diagram with κ_τ(h) columns of height h < |n'_τ| has at most |n_τ| rows. -/
@[grind]
def FitsRanks : Prop :=
  ∀ τ : Φ, rankAt n τ ≤ rankAt n' τ ∧ ∀ h ∈ Ioo (rankAt n τ) (rankAt n' τ), κ τ h = 0

variable {R n n'} (y : (Σ τ : Φ, n τ) × ℕ → R) (α : σ →₀ ℕ) (a : R) (f g : MvPolynomial σ R) (i : σ)
  (F : MvPowerSeries σ R)

/-! ### Substitutions and evaluations -/

/-- For matrices z_τ of size n'_τ×n_τ, the algebra homomorphism f ↦ f(zy) sending variable
y_{(τ,b),i} to Σ_a z_τ(b,a) y_{(τ,a),i}; here `x = (⟨τ, b⟩, i)`. -/
def rowSubst (z : (τ : Φ) → Matrix (n' τ) (n τ) R) :
    MatrixPoly (Σ τ : Φ, n' τ) R →ₐ[R] MatrixPoly (Σ τ : Φ, n τ) R :=
  aeval fun x ↦ ∑ a : n x.fst.fst, z x.fst.fst x.fst.snd a • X (⟨x.fst.fst, a⟩, x.snd)

/-- For maps e_τ from rows to natural numbers, the array over R whose entry at row (τ,a), column
i is 1 if e_τ(a)=i and 0 otherwise. -/
def permArray (e : ∀ τ : Φ, n τ → ℕ) (x : ((τ : Φ) × n τ) × ℕ) : R :=
  if e x.fst.fst x.fst.snd = x.snd then (1 : R) else 0

/-- A numbering of the rows is read as a map to `ℕ`. -/
instance : CoeOut (∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (∀ τ : Φ, n τ → ℕ) := ⟨(· · ·)⟩

/-- The R-linear map sending a coordinate vector ξ to the polynomial Σ_i ξ_i b_i, where the b_i are
the basis products of minors `New.nablaBasis`. -/
abbrev GL.nablaCombination : (WeylIndexFamily n κ → R) →ₗ[R] MatrixPoly ((τ : Φ) × n τ) R :=
  Fintype.linearCombination R (nablaBasis R n κ)

/-- For square matrices `z τ`, the ring homomorphism from polynomials in variables (τ,a,b) to R
evaluating each variable at the matrix entry z_τ(a,b); here `x = ⟨τ, (a, b)⟩`. -/
abbrev GL.evalMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    MvPolynomial ((τ : Φ) × n τ × n τ) R →+* R :=
  MvPolynomial.eval (R := R) fun x : Σ τ : Φ, n τ × n τ ↦ z x.fst x.snd.fst x.snd.snd

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] in
@[simp]
lemma GL.genericMatrixAt_map_evalMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) :
    (genericMatrixAt R n τ).map (evalMatrix z) = z τ := by
  ext a b
  simp [genericMatrixAt]

/-- `f(∂) F (0)` is the sum of `f_d · d! · F_d` over the monomials `d` of `f`. -/
@[local simp↓ low]
lemma jet_eq_sum :
    jet R f F = ∑ d ∈ f.support, f.coeff d * (d.prod fun (_k : σ) (j : ℕ) ↦ ↑j !) * F.coeff d :=
  rfl

/-- The pairing of the monomial `a * X ^ α` with `F` is `a * α! * F.coeff α`. -/
lemma jet_monomial :
    jet R (monomial α a) F = a * (α.prod fun (_k : σ) (j : ℕ) ↦ ↑j !) * F.coeff α := by
  change (monomial α a : MvPolynomial σ R).coeff.sum (fun d b ↦
    b * (d.prod fun (_k : σ) (j : ℕ) ↦ ((j ! : ℕ) : R)) * MvPowerSeries.coeff d F) = _
  rw [show (monomial α a : MvPolynomial σ R).coeff = Finsupp.single α a from rfl]
  exact Finsupp.sum_single_index (by simp)

/-- For the pairing `jet R f F = f(∂) F (0)`, multiplication of `f` by `X i` is adjoint to the
derivative of `F` in `X i`. -/
@[local simp↓]
lemma jet_mul_X : jet R (f * X i) F = jet R f (F.pderiv i) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [add_mul, map_add, LinearMap.add_apply, hp, hq]
  | monomial d r =>
    -- `(d + eᵢ)! = d! (dᵢ + 1)`, the factor produced by `∂ᵢ` on the coefficient of `d + eᵢ`
    have h_fact : ((d + Finsupp.single i 1).prod fun (_k : σ) (j : ℕ) ↦ ((j ! : ℕ) : R)) =
        (d.prod fun (_k : σ) (j : ℕ) ↦ ((j ! : ℕ) : R)) * ((d i : R) + 1) := by
      have h_split (e : σ →₀ ℕ) : (e.prod fun (_k : σ) (j : ℕ) ↦ ((j ! : ℕ) : R)) =
          ((e i)! : R) * (e.erase i).prod fun (_k : σ) (j : ℕ) ↦ ((j ! : ℕ) : R) := by
        conv_lhs => rw [← Finsupp.single_add_erase i e]
        rw [Finsupp.prod_add_index_of_disjoint, Finsupp.prod_single_index (by simp)]
        rw [Finsupp.support_erase]
        exact Disjoint.mono_left Finsupp.support_single_subset
          (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase i _))
      rw [h_split (d + _), h_split d, Finsupp.erase_add, Finsupp.erase_single, add_zero,
        Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
      push_cast
      ring
    have h_mono : monomial d r * X i = monomial (d + Finsupp.single i 1) r := by
      rw [X, monomial_mul, mul_one]
    rw [h_mono, jet_monomial, jet_monomial, h_fact, MvPowerSeries.coeff_pderiv]
    ring

/-- The Fock pairing `⟨a * X ^ α, g⟩` is `α! * a * g.coeff α`. -/
lemma fockPairing_monomial :
    fockPairing R (monomial α a) g = α.prod (fun (_k : σ) (j : ℕ) ↦ j !) * (a * g.coeff α) := by
  have h : fockPairing R (monomial α a) g = jet R (monomial α a) (g : MvPowerSeries σ R) := rfl
  rw [h, jet_monomial, MvPolynomial.coeff_coe, Nat.cast_finsuppProd]
  ring

/-- The Fock pairing of a constant `a` with `g` is `a` times the constant term of `g`. -/
lemma fockPairing_C : fockPairing R (C a) g = a * constantCoeff g := by
  rw [C_apply, fockPairing_monomial, constantCoeff_eq]
  simp

/-- For the Fock form, multiplication by `X i` is adjoint to the derivative in `X i`. -/
lemma fockPairing_mul_X : fockPairing R (f * X i) g = fockPairing R f (pderiv i g) := by
  have h (p q : MvPolynomial σ R) : fockPairing R p q = jet R p (q : MvPowerSeries σ R) := rfl
  rw [h, h, jet_mul_X, MvPowerSeries.pderiv_coe]

/-- The Schur matrix `S_κ(z)` of a family of matrices `z τ` of size `n' τ × n τ`. Let `b` and `b'`
be `nablaBasis` for `n` and `n'`, and let `d` be `schurDetExp n n' κ`. Row `i` holds chosen
coordinates of `b'_i(z y)` in the family `b_j(y) * ∏ τ, det(y_τ) ^ d τ`; see
`sum_schur_smul_eq_rowSubst_of_exists`. The row is unspecified if there are no such coordinates;
they exist under `FitsRanks n n' κ` (`sum_schur_smul_nablaBasis`). It is the map of Weyl modules
induced by `z`; for square `z` it is the restriction of the action on tensors
(`fillingMatrixOver_mul_schur`). -/
def schur (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) :
    Matrix (WeylIndexFamily n' κ) (WeylIndexFamily n κ) R :=
  of (invFun
    (Fintype.linearCombination R fun j ↦ nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) ∘
      rowSubst z ∘ nablaBasis R n' κ)

/-- If `b'_i(z y)` is a combination of the products `b_j(y) * ∏ τ, det(y_τ) ^ d τ`, then row `i`
of the Schur matrix gives the coefficients of such a combination. -/
lemma sum_schur_smul_eq_rowSubst_of_exists (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (i : WeylIndexFamily n' κ)
    (h_coords : ∃ w : WeylIndexFamily n κ → R,
      ∑ j : WeylIndexFamily n κ, w j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
        rowSubst z (nablaBasis R n' κ i)) :
    ∑ j : WeylIndexFamily n κ, schur κ z i j •
      (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
      rowSubst z (nablaBasis R n' κ i) := by
  have h := Function.invFun_eq (f := Fintype.linearCombination R
    fun j ↦ nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) h_coords
  rwa [Fintype.linearCombination_apply] at h

/-- For a family i of fillings, a place τ and a row a, the number of entries of the filling i_τ
equal to a. -/
def tableauWeight {κ : Φ → ℕ → ℕ} (i : WeylIndexFamily n κ) (τ : Φ) (a : n τ) : ℕ :=
  ∑ h : Fin (rankAt n τ), ∑ j : Fin (κ τ h), #{s : Fin h | (i τ).val h j s = a}

variable (n)

/-- For an array `y` over `R`, the polynomial `f(yᵀx)` in `x`, where `f` is the product of leading
minors `New.highestPoly`. Block `τ` uses the first `|n_τ|` columns of `y`. It is the pairing of the
tensors of `x` and `y` (`weylKernel_eq_sum_fillingPoly`). -/
def weylKernel : MatrixPoly ((τ : Φ) × n τ) R :=
  rowSubst (fun τ ↦ of fun i a ↦ y (⟨τ, a⟩, i.val)) (highestPoly R κ (rankAt n))

/-- The Gram matrix `G`: chosen integer coefficients of the generic kernel `weylKernel n κ X` in
the products `b_i(x) * b_j(y)`, where `b` is `nablaBasis`. The kernel is first expanded in the
`b_i(x)` with coefficients in `ℤ[y]`, and row `i` expands the `i`-th coefficient in the `b_j(y)`;
see `sum_weylGram_smul_eq_weylKernel_of_exists`. Both expansions exist, and `toPoly_weylEval` states
the resulting identity. It is the matrix of the form on the Weyl module for which the basis tensors
are orthonormal (`fillingMatrix_transpose_mul_self`). -/
def weylGram : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ :=
  of (invFun (GL.nablaCombination (R := ℤ) κ) ∘
    invFun (GL.nablaCombination (R := MatrixPoly (Σ τ : Φ, n τ) ℤ) κ) (weylKernel n κ X))

/-- If `b` is linearly independent over `ℤ[y]` and the kernel `weylKernel n κ X` is an integer
combination of the products `b_i(x) * b_j(y)`, then `weylGram` gives the coefficients of such a
combination. -/
lemma sum_weylGram_smul_eq_weylKernel_of_exists {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    (n : Φ → Type) [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] (κ : Φ → ℕ → ℕ)
    (h_indep : LinearIndependent (MatrixPoly (Σ τ : Φ, n τ) ℤ)
      (nablaBasis (MatrixPoly (Σ τ : Φ, n τ) ℤ) n κ))
    (h_coords : ∃ G : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ,
      ∑ i : WeylIndexFamily n κ, (∑ j : WeylIndexFamily n κ, G i j • nablaBasis ℤ n κ j) •
        nablaBasis (MatrixPoly (Σ τ : Φ, n τ) ℤ) n κ i = weylKernel n κ X) :
    ∑ i : WeylIndexFamily n κ, (∑ j : WeylIndexFamily n κ, weylGram n κ i j • nablaBasis ℤ n κ j) •
        nablaBasis (MatrixPoly (Σ τ : Φ, n τ) ℤ) n κ i = weylKernel n κ X := by
  obtain ⟨G, hG⟩ := h_coords
  -- The chosen outer coordinates solve the same system, so by independence they are those of `G`.
  set w := Function.invFun (GL.nablaCombination (R := MatrixPoly (Σ τ : Φ, n τ) ℤ) (n := n) κ)
    (weylKernel n κ X) with hw
  have h_solve : GL.nablaCombination κ w = weylKernel n κ X :=
    Function.invFun_eq ⟨fun i ↦ ∑ j, G i j • nablaBasis ℤ n κ j,
      by rw [Fintype.linearCombination_apply]; exact hG⟩
  have h_w (i : WeylIndexFamily n κ) : w i = ∑ j, G i j • nablaBasis ℤ n κ j := by
    have h2 : GL.nablaCombination κ (fun i ↦ ∑ j, G i j • nablaBasis ℤ n κ j) =
        weylKernel n κ X := by
      rw [Fintype.linearCombination_apply]
      exact hG
    exact congrFun (h_indep.fintypeLinearCombination_injective (h_solve.trans h2.symm)) i
  have h_row (i : WeylIndexFamily n κ) :
      ∑ j, weylGram n κ i j • nablaBasis ℤ n κ j = w i := by
    have h := Function.invFun_eq (f := GL.nablaCombination (R := ℤ) (n := n) κ) (b := w i)
      ⟨G i, by rw [Fintype.linearCombination_apply, h_w]⟩
    rwa [Fintype.linearCombination_apply] at h
  rw [← h_solve, Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h_row]

variable {n} in
/-- The integer Gram matrix `New.weylGram` for the row type n and column counts κ, with its entries
mapped into R. -/
abbrev weylGramOver {κ : Φ → ℕ → ℕ} : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R :=
  (weylGram n κ).map (Int.cast : ℤ → R)

/-- The polynomial of a vector ξ of the Weyl module: Σ_i (Gξ)_i b_i, with G the Gram matrix and b_i
the basis minor products. It is the pairing of the tensor of ξ with the tensor of the variables
(`toPoly_eq_sum_fillingPoly`). -/
def toPoly : (WeylIndexFamily n κ → R) →ₗ[R] MatrixPoly ((τ : Φ) × n τ) R :=
  GL.nablaCombination κ ∘ₗ ((weylGram n κ).map (Int.cast : ℤ → R)).mulVecLin

/-- For an array `y` over `R`, the value `b_i(y)` at `y` of the basis product of minors
`b_i = nablaBasis R n κ i`. The vector `weylEval n κ y` of the Weyl module is the evaluation at `y`;
as a tensor it is the tensor of `y` (`fillingMatrixOver_mulVec_weylEval`). -/
def weylEval (i : WeylIndexFamily n κ) : R := (nablaBasis R n κ i).eval y

variable [Fintype m] (z : Matrix m σ R) {R' : Type _} [CommRing R'] [Fintype σ] [DecidableEq σ]

/-! ### Linear substitutions, symmetric powers and polynomials from coefficients -/

/-- For an m×σ matrix z over R, the R-algebra map from polynomials in variables indexed by σ to
those indexed by m sending X_b to ∑_t z_{tb} X_t. -/
def linSubst : MvPolynomial σ R →ₐ[R] MvPolynomial m R := aeval fun s ↦ ∑ t : m, z t s • X t

/-! ### Chain rule and adjoints of linear substitutions -/

/-- If the chain rule `∂_b (phi g) = ∑_t w_t phi (∂_{e t} g)` holds for every variable `g`, it holds
for every polynomial `g`: both sides obey the Leibniz rule. -/
private lemma chain_rule_of_X {α β ι R : Type} [CommRing R] [Fintype ι]
    (phi : MvPolynomial α R →ₐ[R] MvPolynomial β R) (b : β) (e : ι → α) (w : ι → R)
    (h_X : ∀ a : α, pderiv b (phi (X a)) = ∑ t, w t • phi (pderiv (e t) (X a)))
    (g : MvPolynomial α R) :
    pderiv b (phi g) = ∑ t, w t • phi (pderiv (e t) g) := by
  induction g using MvPolynomial.induction_on with
  | C r =>
    have h : phi (C r) = C r := phi.commutes r
    simp [h]
  | add p q hp hq => simp only [map_add, hp, hq, smul_add, Finset.sum_add_distrib]
  | mul_X p a hp =>
    simp only [map_mul, pderiv_mul, map_add, smul_add, Finset.sum_add_distrib, hp, h_X,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

/-- Adjointness for the Fock form. Let `phi` and `ψ` be substitutions whose matrices are transposes
of one another: `ψ (X b) = ∑_t w_t X (e t)` and `∂_b phi = ∑_t w_t phi ∂_{e t}`. If `phi` keeps
constant terms zero then `⟨f, phi g⟩ = ⟨ψ f, g⟩`. -/
private lemma fockPairing_adjoint {α β R : Type} [CommRing R] {ι : β → Type} [∀ b, Fintype (ι b)]
    (phi : MvPolynomial α R →ₐ[R] MvPolynomial β R) (ψ : MvPolynomial β R →ₐ[R] MvPolynomial α R)
    (e : ∀ b, ι b → α) (w : ∀ b, ι b → R)
    (h_const : ∀ a : α, constantCoeff (phi (X a)) = 0)
    (h_ψ : ∀ b : β, ψ (X b) = ∑ t, w b t • X (e b t))
    (h_X : ∀ (b : β) (a : α), pderiv b (phi (X a)) = ∑ t, w b t • phi (pderiv (e b t) (X a)))
    (f : MvPolynomial β R) :
    ∀ g : MvPolynomial α R, fockPairing R f (phi g) = fockPairing R (ψ f) g := by
  have h_cc : ∀ g : MvPolynomial α R, constantCoeff (phi g) = constantCoeff g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      have h : phi (C r) = C r := phi.commutes r
      simp [h]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p a hp => simp only [map_mul, h_const, constantCoeff_X, mul_zero]
  induction f using MvPolynomial.induction_on with
  | C r =>
    intro g
    have h : ψ (C r) = C r := ψ.commutes r
    rw [h, fockPairing_C, fockPairing_C, h_cc]
  | add p q hp hq =>
    intro g
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq]
  | mul_X p b hp =>
    intro g
    rw [fockPairing_mul_X, chain_rule_of_X phi b (e b) (w b) (h_X b), map_mul, h_ψ, Finset.mul_sum,
      map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, hp, mul_smul_comm, map_smul, LinearMap.smul_apply, fockPairing_mul_X]

private lemma linSubst_X {σ m R : Type} [CommRing R] [Fintype m] (z : Matrix m σ R) (s : σ) :
    linSubst z (X s) = ∑ t : m, z t s • X t :=
  aeval_X _ _

private lemma pderiv_X_eq_ite {σ R : Type} [CommRing R] [DecidableEq σ] (i j : σ) :
    pderiv i (X j : MvPolynomial σ R) = if j = i then 1 else 0 := by
  split_ifs with h
  · rw [h, pderiv_X_self]
  · exact pderiv_X_of_ne h

private lemma pderiv_linSubst_X {σ m R : Type} [CommRing R] [Fintype m] [Fintype σ]
    [DecidableEq σ] (z : Matrix m σ R) (i : m) (s : σ) :
    pderiv i (linSubst z (X s)) = ∑ a : σ, z i a • linSubst z (pderiv a (X s)) := by
  classical
  rw [linSubst_X, map_sum]
  simp only [map_smul, Derivation.map_smul, pderiv_X_eq_ite, smul_ite, smul_zero,
    apply_ite (linSubst z), map_one,
    map_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The chain rule for a linear substitution: the derivative of `p(zᵀx)` in `x_i` is
`Σ_a z_{ia} (∂p/∂x_a)(zᵀx)`. -/
lemma pderiv_linSubst {σ m R : Type} [CommRing R] [Fintype m] (z : Matrix m σ R) [Fintype σ]
    [DecidableEq σ] (p : MvPolynomial σ R) (i : m) :
    (linSubst z p).pderiv i = ∑ a : σ, z i a • linSubst z (p.pderiv a) :=
  chain_rule_of_X (linSubst z) i id (z i) (pderiv_linSubst_X z i) p

/-- The substitutions by `z` and by `zᵀ` are adjoint for the Fock form. -/
lemma fockPairing_linSubst {σ m R : Type} [CommRing R] [Fintype m] (z : Matrix m σ R) [Fintype σ]
    [DecidableEq σ] (f : MvPolynomial m R) (g : MvPolynomial σ R) :
    fockPairing R f (linSubst z g) = fockPairing R (linSubst zᵀ f) g :=
  fockPairing_adjoint (ι := fun _ : m ↦ σ) (linSubst z) (linSubst zᵀ) (fun _ ↦ id) z
    (fun s ↦ by simp [linSubst_X, smul_eq_C_mul])
    (fun t ↦ by simp [linSubst_X, transpose_apply])
    (fun t s ↦ pderiv_linSubst_X z t s) f g

variable {n} (a : ℕ) (ψ : R →+* R') (A B : Matrix σ σ R)

variable (σ) in
/-- The exponents of the monomials of degree `a` in variables indexed by `σ`. -/
abbrev Monomials : Type := ↥((univ : Finset σ).finsuppAntidiag a)

omit [DecidableEq σ] in
/-- `linSubst A` substitutes for each variable the linear form of the matching row of `Aᵀ`. -/
lemma linSubst_eq_bind₁ : linSubst A = bind₁ Aᵀ.toMvPolynomial := by
  refine algHom_ext fun s ↦ ?_
  rw [linSubst_X, bind₁_X_right, Matrix.toMvPolynomial]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [transpose_apply, smul_eq_C_mul, X, C_mul_monomial, mul_one]

@[simp]
lemma linSubst_one : linSubst 1 f = f := by
  have h : linSubst (1 : Matrix σ σ R) = AlgHom.id R (MvPolynomial σ R) :=
    algHom_ext fun s ↦ by simp [linSubst_X, Matrix.one_apply, ite_smul]
  rw [h, AlgHom.id_apply]

omit [DecidableEq σ] in
lemma linSubst_mul : linSubst (A * B) f = linSubst A (linSubst B f) := by
  have h : linSubst (A * B) = (linSubst A).comp (linSubst B) := by
    refine algHom_ext fun s ↦ ?_
    simp only [AlgHom.comp_apply, linSubst_X, map_sum, map_smul, Finset.smul_sum, smul_smul,
      Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  rw [h, AlgHom.comp_apply]

omit [DecidableEq σ] in
lemma map_linSubst :
    MvPolynomial.map ψ (linSubst A f) = linSubst (A.map ψ) (MvPolynomial.map ψ f) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have h {S : Type _} [CommRing S] (M : Matrix σ σ S) (x : S) : linSubst M (C x) = C x :=
      (linSubst M).commutes x
    rw [h, map_C, h]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    simp only [map_mul, hp, map_X, linSubst_X, map_sum, smul_eq_C_mul, map_C, Matrix.map_apply]

variable {a f} {S : Type _} [Fintype S] [DecidableEq S] (α : Monomials σ a)

lemma Monomials.degree_eq : α.val.degree = a := by
  rw [Finsupp.degree_eq_sum]
  exact (Finset.mem_finsuppAntidiag.mp α.property).1

lemma Monomials.isHomogeneous_linSubst : (linSubst A (monomial α 1)).IsHomogeneous a := by
  -- a product of powers of linear forms, of total exponent `a`
  have h_prod : linSubst A (monomial α.1 1) = ∏ s : σ, (∑ t : σ, A t s • X t) ^ α.1 s := by
    rw [linSubst, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  have h_deg : ∑ s : σ, 1 * α.1 s = a := by
    simp only [one_mul]
    exact (Finset.mem_finsuppAntidiag.mp α.property).1
  rw [h_prod]
  have key : (∏ s : σ, (∑ t : σ, A t s • (X t : MvPolynomial σ R)) ^ α.1 s).IsHomogeneous
      (∑ s : σ, 1 * α.1 s) := by
    refine IsHomogeneous.prod _ _ _ fun s _ ↦ IsHomogeneous.pow ?_ _
    refine IsHomogeneous.sum _ _ _ fun t _ ↦ ?_
    rw [smul_eq_C_mul]
    exact isHomogeneous_C_mul_X _ _
  rwa [h_deg] at key

/-- A polynomial `f`, homogeneous of degree `a`, is the sum of its terms over the exponents of
degree `a`. -/
lemma sum_monomials_eq_of_isHomogeneous (hf : f.IsHomogeneous a) :
    ∑ β : Monomials σ a, f.coeff β • monomial β 1 = f := by
  classical
  ext d
  have h_term (β : Monomials σ a) : (f.coeff β • monomial (β : σ →₀ ℕ) (1 : R)).coeff d =
      if (β : σ →₀ ℕ) = d then f.coeff d else 0 := by
    rw [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [h]
    · rfl
  rw [MvPolynomial.coeff_sum, Finset.sum_congr rfl fun β _ ↦ h_term β]
  by_cases hd : d.degree = a
  · have h_mem : d ∈ (Finset.univ : Finset σ).finsuppAntidiag a := by
      rw [Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum]
      exact ⟨hd, Finset.subset_univ _⟩
    rw [Finset.sum_eq_single (⟨d, h_mem⟩ : Monomials σ a)]
    · rw [if_pos rfl]
    · exact fun β _ hβ ↦ if_neg fun h ↦ hβ (Subtype.ext h)
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rw [hf.coeff_eq_zero hd]
    exact Finset.sum_eq_zero fun β _ ↦ ite_self 0

/-- The a-th symmetric power: the homomorphism sending a square matrix A to the matrix, in the
monomial basis, of `New.linSubst` A on forms of degree a. -/
def symPowMatrix (a : ℕ) : Matrix σ σ R →* Matrix (Monomials σ a) (Monomials σ a) R where
  toFun A := of fun β α ↦ (linSubst A (monomial α.1 1)).coeff β.1
  map_one' := by
    ext β α
    simp only [of_apply, linSubst_one, coeff_monomial, Matrix.one_apply, Subtype.ext_iff, eq_comm]
  map_mul' A B := by
    ext β α
    -- compose: expand the image under `B` in monomials, then substitute by `A`
    have h := congrArg (fun p : MvPolynomial σ R ↦ (linSubst A p).coeff β.1)
      (sum_monomials_eq_of_isHomogeneous (α.isHomogeneous_linSubst B))
    simp only [map_sum, map_smul, MvPolynomial.coeff_sum, coeff_smul, smul_eq_mul] at h
    rw [of_apply, linSubst_mul, ← h, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun γ _ ↦ mul_comm _ _

/-- For a family `β` of degree-`a` exponent vectors indexed by `S`, the single exponent vector on
the variables `(b, s)` whose value is `β_s(b)`. -/
def exponentOf : (S → Monomials σ a) ↪ σ × S →₀ ℕ where
  toFun β := equivFunOnFinite.symm fun x ↦ (β x.2).1 x.1
  inj' β β' h := by
    funext s
    refine Subtype.ext (Finsupp.ext fun t ↦ ?_)
    exact DFunLike.congr_fun h (t, s)

/-- For a coefficient function F on families β of degree-a exponents, the polynomial ∑_β F(β)
x^β in the variables (b,s). -/
def polyOfCoeffs : ((S → Monomials σ a) → R) →ₗ[R] MvPolynomial (σ × S) R :=
  ∑ β : S → Monomials σ a, monomial (R := R) (exponentOf β) ∘ₗ LinearMap.proj β

lemma symPowMatrix_map : symPowMatrix a (A.map ψ) = (symPowMatrix a A).map ψ := by
  ext β α
  have h : linSubst (A.map ψ) (monomial α.1 1) =
      MvPolynomial.map ψ (linSubst A (monomial α.1 1)) := by
    rw [map_linSubst, map_monomial, ψ.map_one]
  change (linSubst (A.map ψ) (monomial α.1 1)).coeff β.1 =
    ψ ((linSubst A (monomial α.1 1)).coeff β.1)
  rw [h, coeff_map]

end New

end Defs

/-! ## Semi-invariants, substitution, the Fock form and change of coefficients -/

section Nabla

open Finset MvPolynomial Matrix Sigma SetLike

namespace New

variable {σ : Type} {Φ m : Type} {R S : Type}
  {l : Φ × ℕ →₀ ℕ} [CommRing R] [CommRing S]
  {c : m → Φ} (phi : R →+* S) (p q : MvPolynomial σ R) {n n' : Φ → Type _}
  {n'' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (n' τ)]
  (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) {f : MatrixPoly m R}

/-! ### Semi-invariants -/

/-- `f` lies in `New.nabla R c l` iff for every `R`-algebra `S` and all arrays `b`, `y` over `S` we
have `f(y b) = ∏ b(τ, i, i) ^ l(τ, i) · f(y)`. This is the definition. -/
lemma mem_nabla :
    f ∈ nabla R c l ↔
      ∀ (S : Type) [CommRing S] [Algebra R S] (b : Φ × ℕ × ℕ → S) (y : m × ℕ → S),
        aeval (borelMul c b y) f =
          (l.prod fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.fst, p.snd, p.snd) ^ k) * aeval y f :=
  Iff.rfl

/-- Semi-invariants multiply, and their weights add. -/
instance : SetLike.GradedMonoid (nabla R c) where
  one_mem := mem_nabla.mpr fun S _ _ b y ↦ by simp
  mul_mem l₁ l₂ f₁ f₂ hf₁ hf₂ := mem_nabla.mpr fun S _ _ b y ↦ by
    rw [map_mul, map_mul, mem_nabla.mp hf₁ S b y, mem_nabla.mp hf₂ S b y,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), mul_mul_mul_comm]

/-- A minor on `h` rows of colour `τ` and the first `h` columns is a semi-invariant of weight `1`
at `(τ, 0), …, (τ, h - 1)` and `0` elsewhere: a shear keeps the volume and a stretching multiplies
it. -/
lemma minor_mem_nabla {h : ℕ} {τ : Φ} {I : Fin h → m} (hI : ∀ s : Fin h, c (I s) = τ) :
    minor R I ∈ nabla R c (∑ i ∈ range h, Finsupp.single (τ, i) 1) := by
  refine mem_nabla.mpr fun S _ _ b y ↦ ?_
  have h_eval (y' : m × ℕ → S) :
      aeval y' (minor R I) = det (of fun s t : Fin h ↦ y' (I s, t)) := by
    rw [minor, AlgHom.map_det]
    congr 1
    ext s t
    simp
  -- the upper triangular `h × h` corner of `b`
  let U : Matrix (Fin h) (Fin h) S := of fun i t ↦ if (i : ℕ) ≤ t then b (τ, i, t) else 0
  have h_mul : (of fun s t : Fin h ↦ borelMul c b y (I s, t)) =
      (of fun s t : Fin h ↦ y (I s, t)) * U := by
    ext s t
    have h_filter : (range h).filter (· ≤ (t : ℕ)) = range (t + 1) := by
      ext i
      have := t.isLt
      simp only [mem_filter, mem_range]
      omega
    simp only [of_apply, borelMul, hI, Matrix.mul_apply, U]
    rw [Fin.sum_univ_eq_sum_range fun i ↦ y (I s, i) * if i ≤ (t : ℕ) then b (τ, i, t) else 0]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, h_filter]
  have h_U : U.det = ∏ i ∈ range h, b (τ, i, i) := by
    rw [det_of_isUpperTriangular (show U.IsUpperTriangular from fun i t hit ↦
      if_neg (not_le.mpr (show (t : ℕ) < i from hit))),
      ← Fin.prod_univ_eq_prod_range fun i ↦ b (τ, i, i)]
    exact prod_congr rfl fun i _ ↦ if_pos le_rfl
  have h_weight : ((∑ i ∈ range h, Finsupp.single (τ, i) 1).prod
      fun (x : Φ × ℕ) (k : ℕ) ↦ b (x.fst, x.snd, x.snd) ^ k) = ∏ i ∈ range h, b (τ, i, i) := by
    rw [← Finsupp.prod_finsetSum_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    exact prod_congr rfl fun i _ ↦ by
      rw [Finsupp.prod_single_index (by simp), pow_one]
  rw [h_eval, h_eval, h_mul, det_mul, h_U, h_weight, mul_comm]

omit [∀ τ : Φ, Fintype (n' τ)] in
/-- Left substitution `f ↦ f(z y)` keeps the weight: it combines rows of one colour, and so
commutes with the column operations. -/
lemma rowSubst_mem_nabla {f : MatrixPoly ((τ : Φ) × n' τ) R} (hf : f ∈ nabla R fst l) :
    rowSubst z f ∈ nabla R fst l := by
  refine mem_nabla.mpr fun S _ _ b y ↦ ?_
  let act (y' : ((τ : Φ) × n τ) × ℕ → S) (x : ((τ : Φ) × n' τ) × ℕ) : S :=
    ∑ a : n x.1.1, algebraMap R S (z x.1.1 x.1.2 a) * y' (⟨x.1.1, a⟩, x.2)
  have h_eval (y' : ((τ : Φ) × n τ) × ℕ → S) : aeval y' (rowSubst z f) = aeval (act y') f := by
    have h : (aeval y').comp (rowSubst z) = aeval (act y') :=
      algHom_ext fun x ↦ by
        simp only [AlgHom.comp_apply, rowSubst, aeval_X, map_sum, map_smul, Algebra.smul_def, act,
          map_mul, AlgHom.commutes]
    exact DFunLike.congr_fun h f
  have h_act : act (borelMul fst b y) = borelMul fst b (act y) := by
    funext x
    simp only [act, borelMul, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [h_eval, h_eval, h_act, mem_nabla.mp hf]

/-! ### Substitution and the Fock pairing -/

omit [∀ τ : Φ, Fintype (n' τ)] in
private lemma rowSubst_X (w : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (τ : Φ) (b : n' τ) (k : ℕ) :
    rowSubst w (X (⟨τ, b⟩, k)) = ∑ a : n τ, w τ b a • X (⟨τ, a⟩, k) :=
  aeval_X _ _

/-- Substituting by `z'` and then by `z` is substituting by the products `z' τ * z τ`. -/
lemma rowSubst_rowSubst (z' : (τ : Φ) → Matrix (n'' τ) (n' τ) R)
    (f : MatrixPoly ((τ : Φ) × n'' τ) R) :
    rowSubst z (rowSubst (n' := n'') z' f) = rowSubst (fun τ : Φ ↦ z' τ * z τ) f := by
  have h : (rowSubst z).comp (rowSubst (n' := n'') z') = rowSubst fun τ : Φ ↦ z' τ * z τ := by
    refine algHom_ext fun ⟨⟨τ, b⟩, k⟩ ↦ ?_
    rw [AlgHom.comp_apply, rowSubst_X z', rowSubst_X (fun τ : Φ ↦ z' τ * z τ), map_sum]
    simp only [map_smul, rowSubst_X z, Finset.smul_sum, smul_smul, Matrix.mul_apply,
      Finset.sum_smul]
    rw [Finset.sum_comm]
  exact DFunLike.congr_fun h f

@[simp]
lemma rowSubst_one [∀ τ : Φ, DecidableEq (n τ)] (f : MatrixPoly (Sigma n) R) :
    rowSubst (fun τ : Φ ↦ (1 : Matrix (n τ) (n τ) R)) f = f := by
  have h : rowSubst (fun τ : Φ ↦ (1 : Matrix (n τ) (n τ) R)) = AlgHom.id R _ :=
    algHom_ext fun ⟨⟨τ, b⟩, k⟩ ↦ by
      rw [rowSubst_X]
      simp [Matrix.one_apply, ite_smul]
  rw [h, AlgHom.id_apply]

/-- The Fock pairing `⟨p, q⟩` is `∑ p_d · d! · q_d` over the monomials `d` of `p`. -/
lemma fockPairing_eq_sum : fockPairing R p q =
    ∑ d ∈ p.support, p.coeff d * (d.prod fun (_k : σ) (j : ℕ) ↦ (j.factorial : R)) * q.coeff d := by
  have h : fockPairing R p q = jet R p (q : MvPowerSeries σ R) := rfl
  rw [h, jet_eq_sum]
  exact sum_congr rfl fun d _ ↦ by rw [MvPolynomial.coeff_coe]

/-- The Fock pairing is symmetric. -/
lemma fockPairing_comm : fockPairing R p q = fockPairing R q p := by
  classical
  have h (f g : MvPolynomial σ R) : fockPairing R f g = ∑ d ∈ f.support ∪ g.support,
      f.coeff d * (d.prod fun (_k : σ) (j : ℕ) ↦ (j.factorial : R)) * g.coeff d := by
    rw [fockPairing_eq_sum]
    refine sum_subset subset_union_left fun d _ hd ↦ ?_
    rw [notMem_support_iff.mp hd, zero_mul, zero_mul]
  rw [h p q, h q p, union_comm]
  exact sum_congr rfl fun d _ ↦ by ring

lemma map_jet (F : MvPowerSeries σ R) :
    phi (jet R p F) = jet S (MvPolynomial.map phi p) (MvPowerSeries.map phi F) := by
  rw [jet_eq_sum, jet_eq_sum, map_sum, sum_subset (support_map_subset phi p)]
  · exact sum_congr rfl fun d _ ↦ by
      simp only [map_mul, coeff_map, MvPowerSeries.coeff_map, map_finsuppProd, map_natCast]
  · intro d _ hd
    rw [notMem_support_iff.mp hd, zero_mul, zero_mul]

/-- The Fock pairing commutes with a change of coefficients. -/
lemma map_fockPairing :
    phi (fockPairing R p q) = fockPairing S (MvPolynomial.map phi p) (MvPolynomial.map phi q) := by
  have h_coe : MvPowerSeries.map phi (q : MvPowerSeries σ R) = MvPolynomial.map phi q := by
    ext d
    rw [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, coeff_map]
  have h {T : Type} [CommRing T] (f g : MvPolynomial σ T) :
      fockPairing T f g = jet T f (g : MvPowerSeries σ T) := rfl
  rw [h, h, map_jet, h_coe]

/-- The adjoint of substitution by `z` for the Fock pairing is substitution by the transposes. -/
lemma fockPairing_rowSubst [∀ τ : Φ, DecidableEq (n τ)] (p : MatrixPoly ((τ : Φ) × n' τ) R) :
    ∀ q : MvPolynomial (((τ : Φ) × n τ) × ℕ) R,
      fockPairing R (rowSubst z p) q = fockPairing R p (rowSubst (fun τ : Φ ↦ (z τ)ᵀ) q) := by
  classical
  intro q
  rw [fockPairing_comm, fockPairing_comm p]
  refine fockPairing_adjoint (ι := fun b : ((τ : Φ) × n τ) × ℕ ↦ n' b.1.1)
    (rowSubst z) (rowSubst fun τ ↦ (z τ)ᵀ) (fun b d ↦ (⟨b.1.1, d⟩, b.2))
    (fun b d ↦ z b.1.1 d b.1.2) ?_ ?_ ?_ q p
  · rintro ⟨⟨τ, d⟩, k⟩
    rw [rowSubst_X, map_sum]
    exact sum_eq_zero fun a _ ↦ by rw [smul_eq_C_mul, map_mul, constantCoeff_X, mul_zero]
  · rintro ⟨⟨τ, a⟩, k⟩
    rw [rowSubst_X]
    rfl
  · rintro ⟨⟨τ, b⟩, k⟩ ⟨⟨τ', d⟩, k'⟩
    dsimp only
    rw [rowSubst_X]
    simp only [map_sum, Derivation.map_smul, pderiv_X_eq_ite, apply_ite (rowSubst z), map_one,
      map_zero, smul_ite, smul_zero]
    -- only the rows of colour `τ` and the column `k` survive on either side
    by_cases hk : k' = k
    swap
    · simp [hk]
    by_cases hτ : τ' = τ
    swap
    · simp [hτ]
    subst hτ hk
    simp [Prod.ext_iff, Sigma.mk.injEq]

variable [Fintype Φ] {N : Φ → ℕ} {κ κ' : Φ → ℕ → ℕ} {p}

/-- Over a star-ordered domain `R`, `⟨p̄, p⟩ > 0` for every nonzero polynomial `p`. -/
lemma fockPairing_star_self_pos [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsDomain R]
    (hp : p ≠ 0) :
    0 < fockPairing R (MvPolynomial.map (starRingEnd R) p) p := by
  -- a sum of the squared norms `c · star c` with the positive weights `d!`
  rw [fockPairing_comm, fockPairing_eq_sum]
  refine sum_pos (fun d hd ↦ ?_) (support_nonempty.mpr hp)
  rw [coeff_map, starRingEnd_apply]
  have h_weight : 0 < d.prod fun (_k : σ) (j : ℕ) ↦ (j.factorial : R) :=
    prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact star_right_conjugate_pos h_weight (isRegular_iff_ne_zero.mpr (mem_support_iff.mp hd))

/-! ### The weight, and change of coefficients -/

/-- The weight at `(τ, i)` is the number `∑ i < h < N τ, κ τ h` of columns of colour `τ` higher
than `i`. -/
lemma diagramWeight_apply (τ : Φ) (i : ℕ) : diagramWeight N κ (τ, i) = (Ioo i (N τ)).sum (κ τ) := by
  classical
  have h_column (σ : Φ) (h : ℕ) : (∑ j ∈ range h, Finsupp.single (σ, j) 1) (τ, i) =
      if σ = τ ∧ i < h then 1 else 0 := by
    rw [Finsupp.finsetSum_apply]
    have h_one (j : ℕ) : (Finsupp.single (σ, j) 1 : Φ × ℕ →₀ ℕ) (τ, i) =
        if j = i then (if σ = τ then 1 else 0) else 0 := by
      rw [Finsupp.single_apply]
      by_cases hj : j = i <;> simp [hj]
    simp only [h_one, sum_ite_eq', mem_range, ite_and]
    split_ifs <;> rfl
  rw [diagramWeight, Finsupp.finsetSum_apply, sum_eq_single τ]
  · rw [Finsupp.finsetSum_apply,
      show Ioo i (N τ) = (range (N τ)).filter (i < ·) by
        ext h; simp only [mem_Ioo, mem_filter, mem_range, and_comm],
      sum_filter]
    exact sum_congr rfl fun h _ ↦ by
      simp only [Finsupp.smul_apply, h_column, true_and, smul_eq_mul, mul_ite, mul_one, mul_zero]
  · intro σ _ hσ
    rw [Finsupp.finsetSum_apply]
    exact sum_eq_zero fun h _ ↦ by
      rw [Finsupp.smul_apply, h_column, if_neg fun h' ↦ hσ h'.1, smul_zero]
  · exact fun h ↦ absurd (mem_univ τ) h

lemma diagramWeight_add : diagramWeight N (κ + κ') = diagramWeight N κ + diagramWeight N κ' := by
  ext ⟨τ, i⟩
  rw [Finsupp.add_apply, diagramWeight_apply, diagramWeight_apply, diagramWeight_apply,
    ← sum_add_distrib]
  rfl

private lemma map_minor {m : Type} {h : ℕ} (I : Fin h → m) :
    MvPolynomial.map phi (minor R I) = minor S I := by
  rw [minor, minor, RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MvPolynomial.map_X]

@[simp]
lemma map_nablaBasis [∀ τ : Φ, DecidableEq (n τ)] (i : WeylIndexFamily n κ) :
    MvPolynomial.map phi (nablaBasis R n κ i) = nablaBasis S n κ i := by
  simp only [nablaBasis, tableauPoly, map_prod, map_minor]

@[simp]
lemma map_highestPoly : MvPolynomial.map phi (highestPoly R κ N) = highestPoly S κ N := by
  simp only [highestPoly, tableauPoly, map_prod, map_minor]

@[simp]
lemma map_detPow (e : Φ → ℕ) : MvPolynomial.map phi (detPow R n e) = detPow S n e := by
  simp only [detPow, map_prod, map_pow, map_minor]

@[simp]
lemma detPow_zero : detPow R n 0 = 1 := prod_eq_one fun _ _ ↦ pow_zero _

end New

end Nabla

end
