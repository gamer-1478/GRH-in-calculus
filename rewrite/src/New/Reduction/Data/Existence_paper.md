# Existence: admissible data exist at every large $x$

## Original goal
For $0<\varepsilon<1/100$ and every large integer $x$, construct admissible data $D$: ranks $m=2^{e+1}\ge\sqrt x$, $r=3^{e'+1}\ge x^5$ (least),
$s$ with $2^s=m^{22}$, scales $x_1=\lfloor e^{W}\rfloor$ ($W=x^{\varepsilon/6}$), $b$ = least multiple of $q_1x_1$ above $e^{W^6}$,
a *sparse* set of at least $\mathrm{towerDeg}(s)/\log b$ places of class $-1\bmod q_0$, two primes $p_0\ne p_1\in[b^{10},b^{11}]$,
and a prime $N$ with $\log N\in[\log N_-,\log N_-+\sqrt{\log b}]$, all $\equiv1\pmod{q_2^2}$, together with elements of norm $p_0p_1$ in $K$ and $N$ in $E$.

## What the rewrite does
* **Behrend's sets** (`exists_three_term_free`): integer points $v\in\{0,\dots,H-1\}^n$ on a sphere $\sum v_l^2=k$ (pigeonhole on the radius $k$:
  $\ge H^n/(nH^2)$ points); strict convexity of the Euclidean sphere (`eq_of_add_mul_eq_of_sum_sq_eq`:
  $\alpha\alpha'|u-w|^2=(\alpha+\alpha')(\alpha|u|^2+\alpha'|w|^2)-|\alpha u+\alpha'w|^2$) shows no point is a weighted mean of two others; base-$(LH)$
  digit expansion $v\mapsto\sum v_l(LH)^l$ turns a congruence $(\alpha+\alpha')e_2\equiv\alpha e_1+\alpha'e_3\pmod o$ into an equality of digit vectors.
* **Sparse places.** The places $-g^e\in(\mathbb Z/q_1)^\times$ with $g=1+3l_0q_0$ and $e$ in Behrend's set mod $\mathrm{ord}(g)=2^s$ (lifting the exponent);
  a forbidden coincidence $\tau/\sigma\equiv\pm\ell^i$, $\rho/\sigma\equiv\pm\ell^j$ gives a Behrend congruence, hence $e_1=e_2=e_3$ and $\ell^{2i}\equiv1\pmod{2^{s+1}}$,
  impossible for the order of $\ell$ (`exists_large_isSparse`, `exists_isSparse`).
* **Primes**: Siegel–Walfisz windows $[U,U+W]\ni\log p$, $p\equiv1\pmod{(q_0d)^k}$ (imported from `Lib.Analytic.Primes`).
  The element of norm $p_0p_1$ is an integer point $(A,B)$, $A^2+dB^2=4p_0p_1$: among $h+1$ split primes two lie in the same class of reduced
  binary quadratic forms of discriminant $-d$ (pigeonhole in `reducedForms`), and Gauss composition gives the representation (`exists_ne_norm_form`).
  The level $N\equiv1\pmod4$ is $a^2+b^2$ (Fermat), so $\pi_N=a+b\,\zeta^{q_1/4}$ has $\pi_N\bar\pi_N=N$.
* Real-variable scale choices (least multiple $b$ above $e^{W^6}$, $\log\lfloor e^W\rfloor\in[W-1,W]$, $W^ne^W\le e^{W^6}$) are proved directly; the assembly
  `eventually_exists_data` is as in the original, from `IsLargeScale`, `IsAdmissibleData`, `HasFields`.

## Original vs. rewrite
| original | rewrite |
|---|---|
| pigeonhole in `ClassGroup (𝓞 K)`, `FinPlace K`, principal ideals | pigeonhole on `reducedForms d`, Gauss composition |
| `y : 𝓞 (E)` with $y\bar y=N$ | `y : ℂ`, `y ∈ E`, integral, from $N=a^2+b^2$, $i=\zeta^{q_1/4}$ |
| `classNumber P.K` | `classNumberK P.d` |
Open: (see sorries) the cyclic-order lemma for $g$, `placeClass_sq_eq`, the assembly of `D`, `exists_ne_norm_form`, `exists_prime_pair_norm`,
the asymptotic `exists_eventually_isLargeScale`, `q₂_sq_le`, the $\pi_N$ construction.

## Sources
* F. Behrend, *On sets of integers which contain no three terms in arithmetic progression*, PNAS 32 (1946) 331–332.
* B. Green, J. Wolf, *A note on Elkin's improvement of Behrend's construction*, arXiv:0810.0732; K. O'Bryant, arXiv:0811.3057.
* N. Alon, A. Shapira, *A characterization of easily testable induced subgraphs* (2006) and A. Shapira, *Behrend-type constructions for sets of linear equations*, Acta Arith. (2006).
* Siegel–Walfisz: Davenport, *Multiplicative Number Theory*, ch. 22.
* D. Cox, *Primes of the form $x^2+ny^2$*, Thm 7.7 (composition of forms, class number).
* Mathlib `Archive`/`Mathlib.Combinatorics.Additive.AP.Three.Behrend`.
