# Lib/Analytic/DirichletTheta — theta series of Dirichlet characters

## Original goal
For a Dirichlet character $\chi$ mod $q$ of parity $j\in\{0,1\}$ the theta series
$\theta_\chi(u)=u^{1/2}\sum_{n\ge1}\chi(n)\,w(nu)$, $w(z)=z^je^{-\pi z^2}$, has Mellin transform
$\int_0^\infty\theta_\chi(u)u^{s-1/2}\frac{du}u=\Gamma_j(s)L(s,\chi)$ for $\operatorname{Re}s>0$, satisfies
$|\theta_\chi(1/(qu))|=|\theta_\chi(u)|$ for primitive $\chi$ (functional equation in absolute value), and
decays like $e^{-u}$ at both ends. This is the analytic engine of the zero-density estimate for quadratic twists.

## What the rewrite does
Same definitions and exports (`gaussianMonomial`, `gaussianTheta`, `thetaSeries`, `gaussianMellin`,
`mellin_thetaSeries`, `hasMellin_thetaSeries_char`, `norm_thetaSeries_inv`, `integral_norm_thetaSeries_div`, …).
1. **Decay.** $t^je^{-\pi t^2}\le3e^{-2t}$ (completing the square $\pi t^2-3t+1>0$). The tail sum
   $\sum_{n\ge1}3E^{2n}=3E^2/(1-E^2)$, $E=e^{-t}$, is $\le3E/t$ because $t\le\sinh t$ (the new step).
2. **Mellin of the Gaussian.** $\int_0^\infty w(z)z^{s-1}dz=\tfrac12\pi^{-(s+j)/2}\Gamma(\tfrac{s+j}2)=\tfrac12\Gamma_{\mathbb R}(s+j)$:
   substitute $u=z^2$ (`mellin_pow_mul_comp_sq`) and scale the Gamma integral (`mellin_exp_neg_pi_mul`).
3. **Term-by-term Mellin transform.** $\int u^{s-1}c(n)w(nu)du=c(n)n^{-s}\Gamma_j(s)$; summing against
   $\sum n^{-\sigma}<\infty$ gives $\Gamma_j(s)L(s,c)$ for $\operatorname{Re}s>1$ (dominated convergence; 1 sorry left, the summability of the term integrals).
4. **Poisson summation.** In each class $a$ mod $q$ the Gaussian/odd-Gaussian Poisson formula
   $\sum_ne(an)w(n/t)=i^jt\sum_nw((n+a)t)$ (Mathlib's Hurwitz kernel functional equations); combining classes with
   the Fourier coefficients $\mathcal F^{-1}\chi$ gives $t|\sum\chi(n)w(nt)|=|\sum\mathcal F^{-1}\chi(n)\,w(n/(qt))|$.
5. **Bounds and continuation.** Poisson makes $|\sum\chi(n)w(nt)|\le3qe\,e^{-t}$ for all $t>0$, so the Mellin
   transform is holomorphic on $\operatorname{Re}s>0$ and equals $\Gamma_jL$ there (identity theorem).
6. **Functional equation (modulus).** For primitive $\chi$, $\mathcal F^{-1}\chi=\tau(\chi)q^{-1}\bar\chi$, $|\tau|=\sqrt q$ (from
   `PolyaVinogradov`), hence $|\theta_\chi(1/(qt))|=|\theta_\chi(t)|$, and $\int_0^\infty|\theta_\chi|\frac{du}u=2\int_{q^{-1/2}}^\infty|\theta_\chi|\frac{du}u$
   (substitution $u\mapsto1/(qu)$, fixed point $q^{-1/2}$; applied on $(q^{-1/2},\infty)\to(0,q^{-1/2})$ through `image_inv_const_mul_Ioi`, `integral_image_eq_integral_abs_deriv_smul`).

## Original vs. rewrite
| original | rewrite |
|---|---|
| geometric bound by $t+1\le e^t$ | $t\le\sinh t$ |
| `hasSum_mellin_pi_mul_sq` | direct term-by-term Mellin by scaling, `hasSum_integral_of_summable_integral_norm` |
| Gaussian Mellin via `hasSum_mellin_pi_mul_sq` | Gamma-integral scaling `mellin_exp_neg_pi_mul` |
| substitution $u=t^2$ by `mellin_comp_rpow` | change of variable `integral_comp_rpow_Ioi` with $g(y)=y^{(s+k)/2-1}F(y)$ |
| $\int_0^\infty\theta_{\mu\chi}=\Gamma/L$ via `mul_mu_eq_one` inside `eq_inv_of_mul_eq_one_right` | $\Gamma/L$ cleared by `eq_div_iff`, closed by one `linear_combination` |
| $\mathbb Z$-sum halved with `tsum_int_eq_zero_add_two_mul_tsum_pnat` | split $\mathbb Z=\mathbb N\sqcup(-\mathbb N-1)$, shift the negative half by evenness |
| Fourier dual sum via one `h_value` identity | weighted combination `hasSum_sum`/`convert` of the dual class sums |
| $|\theta(1/(qt))|=|\theta(t)|$ by one rewrite chain | explicit constants: $A(1/(qt))=\sqrt q\,t\,A(t)$, then $\sqrt{(qt)^{-1}}\sqrt q\,t=\sqrt t$ |
| continuation by `eqOn_of_preconnected_of_eventuallyEq` | difference of the two sides vanishes: `eqOn_zero_of_preconnected_of_eventuallyEq_zero` |
| fold $(0,r]\to(r,\infty)$ | fold $(r,\infty)\to(0,r)$; `image_inv_const_mul_Ioo` renamed `image_inv_const_mul_Ioi` |
Open (1 sorry): summability of the term integrals in `mellin_gaussianTheta` (each is $|c(n)|\,n^{-\sigma}\int_0^\infty u^{\sigma-1}|w(u)|\,du$ by $u\mapsto nu$, and $\sum n^{-\sigma}<\infty$). Filled on 2027-01-02, not yet compiled: the pointwise `cpow` identity in `mellin_pow_mul_comp_sq` ($\log t$ is real, so $(t^2)^a=t^{2a}$); integrability of each term (the base integral converges since $|w(u)|\le3e^{-2u}\le3e^{-u}$, then scale $u\mapsto nu$); the sum–integral exchange (pull $u^{s-1}$ into the series); and the two bookkeeping steps in `hasSum_mul_gaussianMonomial_of_classes` ($q\mid n-a$ exactly, and $(a+qm)t=(m+a/q)(qt)$). Previously also:  integrability/summability of the term integrals and the sum–integral exchange in
`mellin_gaussianTheta`; regrouping $\mathbb Z$ by residue classes in `hasSum_mul_gaussianMonomial_of_classes`.
Poisson summation itself is taken from Mathlib's kernels (not re-derived from Fourier inversion).

## Sources
Davenport, *Multiplicative Number Theory*, ch. 9; Montgomery–Vaughan, *MNT I*, §10.1 (cited from memory);
Mathlib `NumberTheory/LSeries/HurwitzZetaEven.lean`, `HurwitzZetaOdd.lean`.
