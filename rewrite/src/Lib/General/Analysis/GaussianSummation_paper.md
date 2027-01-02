# Lib/General/Analysis/GaussianSummation — Gaussian summation over $\mathbb Z^n$

## Original goal
There is no file of this name in the original. It is a concept file (task T2 in QUEUE.md): one theorem that replaces
scattered Poisson-summation steps. The original proof uses theta transformation formulas in several places, either
through Mathlib's one-dimensional Hurwitz kernels (DirichletTheta) or through abstract theta functionals over the
adeles (Lib/Weil, Lib/SiegelWeil). CONCEPTS.md surveys which files could use this theorem.

## What the rewrite does
For a real positive definite $n\times n$ matrix $A$ and real vectors $a,b$,
$$\sum_{m\in\mathbb Z^n}e^{-\pi(m+a)^TA(m+a)+2\pi i\,b\cdot m}=\det(A)^{-1/2}\sum_{k\in\mathbb Z^n}e^{-\pi(k-b)^TA^{-1}(k-b)+2\pi i\,a\cdot(k-b)},$$
with absolute convergence on the left (`hasSum_gaussian`, `summable_gaussian`; with $b=0$, `tsum_gaussian_shift`).

The proof is an induction on $n$ and uses only calculus and matrix algebra.
1. **Dimension one** (`hasSum_gaussian_one`). For $c>0$: $\sum_m e^{-\pi c(m+\alpha)^2+2\pi i\beta m}=c^{-1/2}\sum_k
   e^{-\pi(k-\beta)^2/c+2\pi i\alpha(k-\beta)}$. This is Mathlib's Gaussian Poisson formula
   `Complex.tsum_exp_neg_quadratic` after expanding the squares.
2. **Completing the square** (`Q_cons`). Write $c=A_{00}$, $r$ for the rest of the first row, $B$ for the lower block and
   $S=B-rr^T/c$. Then $x^TAx=c\,(x_0+r\cdot y/c)^2+y^TSy$ for $x=(x_0,y)$.
3. **The Schur complement** is positive definite (`schur_posDef`: $y^TSy$ is $x^TAx$ at $x_0=-r\cdot y/c$), and
   $\det A=c\det S$ (`det_eq_corner_mul_det_schur`: clear the first column by row operations, then expand).
4. **The dual form** (`Q_inv_cons`): $u^TA^{-1}u=u_0^2/c+(v-u_0r/c)^TS^{-1}(v-u_0r/c)$ for $u=(u_0,v)$, checked by solving
   $Aw=u$ by hand.
5. **Induction step** (`statement_succ`). Sum over $m_0$ first with step 1 (shift $\alpha=a_0+r\cdot(m'+a')/c$), then over
   $m'$ with the induction hypothesis for $S$ and the phase $b'+\frac{k_0-b_0}{c}r$; the extra phases cancel, and step 4
   turns the result into the dual sum for $A$. Each exchange of sums is justified by absolute convergence, with a bound
   on $\sum_m e^{-\pi Q(m+a)}$ uniform in the shift (`tsum_le_of_statement`, itself a consequence of the formula).
6. **Odd weight** (`hasSum_odd`). Differentiating the one-dimensional even identity in $\alpha$, term by term
   (`hasDerivAt_tsum_shift`, `hasDerivAt_tsum_dual`, with the bound $|x|e^{-sx^2}\le\sqrt{2/s}\,e^{-sx^2/2}$), gives
   $\sum_ke(ak)\,k\,e^{-\pi k^2/c}=i\,c^{3/2}\sum_m(m+a)e^{-\pi c(m+a)^2}$. DirichletTheta uses the even and odd cases.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Poisson summation for $z^je^{-\pi z^2}$ from Mathlib's Hurwitz kernels (in DirichletTheta) | this theorem at $n=1$, and its derivative in the shift |
| theta functionals on the adeles defined by invariance (Lib/Weil) | not replaced yet; CONCEPTS.md says what would have to change |
No sorry. Compiled with Lean 4.35 and the pinned Mathlib on 2027-01-02. Not covered: complex symmetric $A$ (theta
functions on complex tori) and the integral version (the Fourier transform of $e^{-\pi x^TAx}$), which
Lib/Weil/Construction/HeisenbergModel needs.

## Sources
Mathlib, `Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean` (`Complex.tsum_exp_neg_quadratic`) and
`Analysis/Calculus/SmoothSeries.lean` (termwise differentiation). Completing the square with the Schur complement is
standard linear algebra (e.g. Horn–Johnson, *Matrix Analysis*, §0.8.5, cited from memory). The theta transformation
for a positive definite form is classical (e.g. Mumford, *Tata Lectures on Theta I*, §II.5, cited from memory).
