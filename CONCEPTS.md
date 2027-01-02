# Concepts

Which broad concept replaces which scattered ones, and where it is used. Each chat adds the lines for its own work.

## Gaussian summation over ℤⁿ (task T2, pilot)

**The theorem.** For a real positive definite `n × n` matrix `A` and real vectors `a`, `b`,

$$\sum_{m\in\mathbb Z^n} e^{-\pi (m+a)^{T}A(m+a) + 2\pi i\, b\cdot m}
  = \det(A)^{-1/2}\sum_{k\in\mathbb Z^n} e^{-\pi (k-b)^{T}A^{-1}(k-b) + 2\pi i\, a\cdot(k-b)} .$$

With `b = 0` this is the statement in the task. Lean: `New.GaussianSummation.hasSum_gaussian` in
`rewrite/src/Lib/General/Analysis/GaussianSummation.lean` (see its `_paper.md`).

**What Mathlib has.** Only dimension one: Poisson summation on ℝ (`Real.tsum_eq_tsum_fourier`), its Gaussian case
`Complex.tsum_exp_neg_quadratic` (complex width and shift), the Jacobi theta functional equation, and the Hurwitz
kernels `evenKernel`/`oddKernel` with their functional equations, which DirichletTheta used. The Fourier transform of
a Gaussian is known on ℝ and for isotropic Gaussians `e^{-b|x|²}` on an inner product space, not for a general
quadratic form. There is no Poisson summation on ℤⁿ for n ≥ 2 and no theta transformation for a matrix `A`.

**How it is proved (elementary).** Induction on `n`. Split off the first coordinate and complete the square:
`xᵀAx = c (x₀ + r·x'/c)² + x'ᵀ S x'` with `c = A₀₀`, `r` the rest of the first row and `S = B − r rᵀ/c` the Schur
complement, which is again positive definite, with `det A = c det S`. One-dimensional Poisson summation in `x₀` and
the induction hypothesis for `S` give the right side; the dual form `A⁻¹` appears through the identity
`uᵀA⁻¹u = u₀²/c + (u' − u₀r/c)ᵀ S⁻¹ (u' − u₀r/c)`, checked by solving `Aw = u` by hand. Absolute convergence and the
exchange of sums come from the same splitting. Only calculus, the one-dimensional Gaussian Poisson formula and
matrix algebra are used.

**Survey: which files could use it.**

| File or folder | Verdict | Why |
|---|---|---|
| `Lib/Analytic/DirichletTheta` (rewritten) | **Fits** | Its Poisson step `poisson_summation_gaussianMonomial` is the case `n = 1`, `A = (t²)`, shift `a`. The odd case (`z e^{-πz²}`) follows by differentiating in `a`. Done in the pilot: the step no longer goes through the Hurwitz kernels. |
| `Lib/Weil/Construction/HeisenbergModel` (rewritten) | **Fits after changes** | Its two sorries (`HeisenbergRn.isVacuum`) are a Gaussian *integral* with a linear phase on ℝⁿ × ℝⁿ, not a lattice sum. The same completing-the-square induction proves the integral version (the Fourier transform of `e^{-πxᵀAx}`); the summation theorem itself does not apply. |
| `Lib/Weil/Construction/WeilOperators`, `Lib/Weil/DualPair/Kronecker` (rewritten) | **Does not fit** | They work with an abstract Heisenberg group and vacuum, or with Kronecker matrices; no theta series over a lattice occurs. |
| `Lib/Weil/Construction/AdelicRepresentation`, `Lib/Weil/MixedModel/*`, `Lib/Weil/DualPair/Defs`, `ThetaIntegrals` (original, not rewritten) | **Fits after changes** | The original defines the theta functional abstractly, as the unique functional on `𝒮(V(𝔸))` invariant under rational Heisenberg translations, and proves existence by averaging. If it is rewritten as the explicit sum `∑_{ξ ∈ L} φ(ξ)` with a Gaussian at the infinite places and characteristic functions of cosets at the finite places, the finite part becomes a shift `a` (coset of `L`) and a character `b`, and the invariance needed (`ϱ(γ)`, the Weil element `w`) is exactly this theorem with `A` the Gram matrix of `L` (times `t`). Over the adeles as written, it does not fit. |
| `Lib/SiegelWeil` (original, not rewritten) | **Partly fits** | `OneVector` (class Gauss sums, residue classes) and `Tower/LineGaussSums` use theta series of definite hermitian lattices `∑_v e^{-πt h(v)}`; their inversion `t ↦ 1/t` is this theorem with `A = t·Gram(h)` (a hermitian lattice in ℂᵐ is a real lattice in ℝ²ᵐ). `Formula`, `RallisInner` and `Tower/ConstantTerm` compare theta integrals with Eisenstein series over the adeles and use the theta functional only through its invariance; they fit only after the theta functional is made explicit as above. `Mass` and `NeighbourLattices` count lattices and do not use Gaussian sums. |
| `Lib/Shimura/ComplexTheta/*`, `Lib/CM/Sigma/*` (rewritten) | **Does not fit as stated** | Theta functions on complex tori `ℂⁿ/Λ` (Appell–Humbert series, the sigma function) use a complex symmetric form and mostly their quasi-periodicity under `Λ`, not the inversion `A ↦ A⁻¹`. A version of the theorem for complex symmetric `A` with positive definite real part (by analytic continuation in the entries of `A`) would cover the inversion if a later file needs it. |
| Theta files in `New` (original: `OneLift/ComparisonOperator`, `Determinant/Exchange`, `UpperBound/Objects`, `Derivatives/Vacuum`, `Congruences/Lifting`, …, 104 files) | **Mostly fits after changes** | They use adelic theta kernels `pairTheta`, `thetaKernel` of dual pairs built on the abstract theta functional of `Lib/Weil`. Once that functional is an explicit lattice sum, the archimedean computations (`Derivatives/Vacuum`: vacuum vectors, `IntegralVacuum`) are Gaussian sums with matrix `A` and polynomial factors, which the theorem and its derivatives in `a` cover. The p-adic parts (`Derivatives/FormalGroup`, `Sharpness`) do not fit. The two rewritten files that mention theta (`New/Main`, `New/Reduction/IntegralTargetForms`) only name it. |

**Until this pilot is merged**, Q045, Q091, Q106 and Q154 wait (task list in QUEUE.md).
