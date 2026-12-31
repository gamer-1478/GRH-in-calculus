# Parameter integrals, analyticity and determinant integrals

## Original goal
(1) If $F_yx$ is integrable for each $x$, the operator $x\mapsto\int F_yx\,d\mu$ is bounded. (2) A function
$f(x,k)$, continuous in $(x,k)$ and holomorphic in $x\in\mathbb C^n$, is analytic in $x$ uniformly in $k$, so
$\int f(x,k)\,d\mu(k)$ is analytic. (3) Schwarz lemma, differentiation under the integral, Mellin integrals.
(4) Euler's beta integral and Hua's upper bound for integrals of negative powers of determinants. These are used to
prove convergence and analyticity of zeta/period integrals in the GRH argument.

## What the rewrite does
1. Boundedness: the graph of $x\mapsto F_{\cdot}x\in L^1$ is closed (a.e.-convergent subsequence).
2. **Polydisc Cauchy formula** (`integral_torusKernel`), by Fubini and induction on the number of variables:
$$f(w)=\int_{[0,2\pi]^n}\prod_i\frac{\zeta_i-c_i}{2\pi(\zeta_i-w_i)}\,f(\zeta)\,d\theta,\qquad\zeta_i=c_i+re^{i\theta_i}.$$
   The factors $(\zeta_i-w_i)^{-1}$ are analytic in $w$ with values in continuous functions of $(k,\theta)$, and
   $\theta$-integration is a bounded operator; hence analyticity.
3. **Gamma trick** (`lintegral_add_inv_rpow_of_gaussian`): if $\int e^{-\tau q}=C\tau^{-a}$ then
$$\int(c+q)^{-s}=C\,\frac{\Gamma(s-a)}{\Gamma(s)}\,c^{-(s-a)}.$$
   With $q=t^2$ this is Euler's beta integral; with $q=|y|^2$ on $\mathbb C^k$ it gives $\pi^k/k!$.
4. Hua: substitute $vS+a=yC$ where $M=C^*C$, so $\det=|\det C|^2(1+|y|^2)$; then add the rows one at a time.
5. $A\mapsto SA+c$ acts column by column, so the Jacobian is $|\det S|^{2k}$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| induction on dimension, splitting one variable and enlarging the compact set | one torus integral over $n$ angles |
| Haar-normalisation lemma for $\int(c+q)^{-s}$ | Gamma integral + Gaussian |
| Kronecker product for the Jacobian | product of $k$ copies of $S$ |

Sorries: 1 (the Fubini splitting step inside `integral_torusKernel`).

## Sources
- Polydisc Cauchy formula and Osgood's lemma: <https://math.okstate.edu/people/lebl/scv-s14/scv.pdf>,
  <https://ocw.mit.edu/courses/18-117-topics-in-several-complex-variables-spring-2005/e5160ae1a49ffbf3485959b1602004c8_18117_lec03.pdf>.
- L. K. Hua, *Harmonic Analysis of Functions of Several Complex Variables in the Classical Domains*, AMS 1963 (as cited
  by the original).
