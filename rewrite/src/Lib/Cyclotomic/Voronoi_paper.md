# Lib/Cyclotomic/Voronoi — a small integer in all Stickelberger ideals, via Voronoi's congruence

## Original goal
The bound for the odd part of the Tate–Shafarevich group (`Lib/Cyclotomic/OddSha`) needs, for
$N\ge1$ and $e\ge1$, one nonzero integer $X\le 2^{(N+e+3)^6}$ with two properties
(`IsStickelbergerBound N e X`):

1. for every prime $\ell$ there is $c\equiv1\pmod N$ prime to $\ell$ with
   $(c^e-1)(c^{e+1}-1)\mid X$;
2. for $c\equiv1\pmod N$ and every character $\psi$ mod $N$ with $\psi(-1)=-(-1)^e$ (values in a
   domain of characteristic $0$), some $w$ has, for all $m\ge1$ prime to $c$,
   $$(c^{e+1}-1)X\equiv 2w\sum_{0\le a<Nm}\Big\lfloor\frac{ca}{Nm}\Big\rfloor a^e\psi(a)\pmod m.$$

The right side is a twisted Stickelberger sum; property 2 says $X$ lies in all the Stickelberger
ideals, up to the factor $c^{e+1}-1$.

## What the rewrite does
Everything is a finite sum of integers or an explicit integer matrix.

1. **Integer Bernoulli numbers.** `intBernoulli` is the integer sequence with
   $b_0=1$ and $b_{n}=-\sum_{k<n}\frac{n!}{(k+1)!}\binom{n+1}{k}b_k$. From
   $\sum_{k\le n}\binom{n+1}{k}B_k=0$ one gets $b_i=(i+1)!B_i$ (`intCast_intBernoulli`).
2. **An integer Bernoulli polynomial.** `stickPoly` $=\sum_{k\le e+1}c_kX^{k+1}$ with
   $c_k=\frac{(e+1)!\binom{e+2}{k+1}}{(e+2-k)!}\,b_{e+1-k}\,N^{e+1-k}\in\mathbb Z$ (the quotient is exact:
   `factorial_dvd_stick`). Read in $\mathbb Q[X]$ it equals
   $(e+1)!N^{e+2}\big(B_{e+2}(X/N)-B_{e+2}\big)$ (`map_stickPoly`), by expanding $B_{e+2}$ in monomials.
3. **Power sums along a progression** (`exists_sq_dvd_factorial_mul_sum_pow_sub`). With $p$ = `stickPoly`,
   $B_{e+2}(1+x)=B_{e+2}(x)+(e+2)x^{e+1}$ gives $p(t+N)-p(t)=N(e+2)!\,t^{e+1}$. Telescoping,
   $p(a+uN)-p(a)=N(e+2)!\sum_{i<u}(a+iN)^{e+1}$. Taylor's formula to second order,
   $p(a+uN)=p(a)+p'(a)uN+k(uN)^2$, then gives
   $(e+2)!\sum_{i<u}(a+iN)^{e+1}\equiv\beta u\pmod{u^2}$ with $\beta=p'(a)=(e+2)!N^{e+1}B_{e+1}(a/N)$.
4. **Hurwitz's formula** (`sum_mul_bernoulli_eq_neg_mul_LFunction`): $L(\chi,-e)=N^e\sum_a\chi(a)\zeta(a/N,-e)$
   and $\zeta(x,-e)=-B_{e+1}(x)/(e+1)$, so $\sum_a\chi(a)\beta(a)=-(e+2)!(e+1)N\,L(\chi,-e)$.
5. **Parity** (`LFunction_neg_nat_eq_zero_iff`). If $\chi(-1)=(-1)^e$: pair $a$ with $-a$. Since
   $\mathrm{val}(-a)/N=1-\mathrm{val}(a)/N$ (or $0$, with $B_{e+1}(0)=B_{e+1}(1)$, when $a=0$) and
   $B_n(1-x)=(-1)^nB_n(x)$, the Bernoulli integers satisfy $\beta(-a)=(-1)^{e+1}\beta(a)$
   (`int_bernoulli_neg_val`), so $\sum\chi(a)\beta(a)$ equals its own negative and $L(\chi,-e)=0$.
   Conversely, a zero at $-e$ forces the Gamma factor to vanish there (the symmetry of zeros from
   `Lib/Analytic/ZeroSymmetry`, and $L(\chi^{-1},1+e)\ne0$), and $\Gamma_{\mathbb R}(s)$ or
   $\Gamma_{\mathbb R}(s+1)$ vanishes only at even, resp. odd, negative integers.
   So for $\chi(-1)=-(-1)^e$ the twisted sum is nonzero (`sum_mul_bernoulli_ne_zero`).
6. **Voronoi's congruence** (`voronoi_congruence`). For $f=Nm$ and $c\equiv1\pmod N$ prime to $m$,
   multiplication by $c$ permutes the residues mod $f$. The representative of $ct$ is
   $ct-fk_t$ with $k_t=\lfloor ct/f\rfloor$, $\chi$ has the same value there as at $t$, and
   $(ct-fk_t)^{e+1}\equiv(ct)^{e+1}-(e+1)(ct)^efk_t\pmod{f^2}$. Summing over $t$ gives
   $(c^{e+1}-1)\sum\chi(t)t^{e+1}\equiv(e+1)c^ef\sum k_t\chi(t)t^e\pmod{f^2}$. Combined with step 3
   class by class (`voronoi_congruence_bernoulli`) this links $\sum\chi(a)\beta(a)$ to the
   Stickelberger sum modulo $m$.
7. **The matrix.** $T=(g(t/s))_{s,t}$ on the units mod $N$ with
   $g(t)=2\beta(t)+(-1)^e[t=1]+[t=-1]$. Each character is an eigenvector,
   $T\chi=\lambda_\chi\chi$ with $\lambda_\chi=\sum_t\chi(t)g(t)$ (`mulVec_mulChar_eq_sum_smul`, by the
   substitution $t=sw$). By step 5, $\lambda_\chi=2\sum\chi\beta\ne0$ for one parity and
   $\lambda_\chi=2(-1)^e$ for the other. If $wT=0$ then $w\cdot\chi=0$ for every $\chi$, and
   orthogonality $\sum_\chi\chi(a^{-1})\chi(t)=\varphi(N)[t=a]$ gives $w=0$; so $\det T\ne0$
   (`det_ne_zero_of_forall_sum_mul_ne_zero`). Applying the adjugate to $T\chi=\lambda_\chi\chi$ shows
   $\lambda_\chi\mid\det T$.
8. **Sizes.** The Fourier series $-\frac{(2\pi i)^k}{k!}B_k(x)=\sum_{n\ge1}n^{-k}(e(nx)+(-1)^ke(-nx))$
   has terms of size $\le 2/n^2$, so $|B_{e+1}(x)|\le(e+1)!\,\pi^2/3<17(e+1)!$ (`abs_bernoulliFun_lt`).
   Hence every entry of $T$ is at most $64M$, $M=(e+2)!N^{e+1}(e+1)!$, and
   $|\det T|\le\varphi(N)!\,(64M)^{\varphi(N)}$. With $y=N+e+3$, every base is at most $2y$ and every
   exponent at most $y$, and the exponents add up to $3y^3+9y^2+6y\le y^6$
   (`mul_sub_one_mul_le_two_pow_of_le`).
9. **Assembly** (`exists_isStickelbergerBound`).
   $X=((1+N)^e-1)((1+N)^{e+1}-1)((1+2N)^e-1)((1+2N)^{e+1}-1)\,|\det T|$. Property 1: a prime $\ell$
   cannot divide both $1+N$ and $1+2N$ (`exists_modEq_one_coprime_dvd_of_prime`). Property 2:
   $X=\lambda_\psi u$, and step 6 turns $(c^{e+1}-1)\lambda_\psi u$ into the Stickelberger sum modulo $m$.

## Original vs. rewrite
| In the original | In the rewrite |
|---|---|
| integrality of $(i+1)!B_i$ by an existential induction | the explicit integer sequence `intBernoulli` |
| integer polynomial by `lifts_iff_coeff_lifts` | the explicit polynomial `stickPoly` with integer coefficients `stickCoeff` |
| power sum by induction on $u$ | telescoping sum `Finset.sum_range_sub` |
| trivial zeros, both directions from the Gamma factor | vanishing direction by the reflection $B_n(1-x)=(-1)^nB_n(x)$ (pairing $a$ with $-a$); non-vanishing direction from the Gamma factor's poles |
| $\det T\ne0$ via `sum_characters_eq` | left kernel and the orthogonality relation `sum_char_inv_mul_char_eq` |
| Bernoulli bound with $\zeta(2)$ times $6$ | termwise bound $2/n^2$, giving $\pi^2/3$ |
| size bound by `apply_rules` | explicit exponent count $3y^3+9y^2+6y\le y^6$ |

Sorries: none. Nothing compiled; some `simp` and cast steps will need repair in the compile stage.

## Sources
- K. Ireland, M. Rosen, *A Classical Introduction to Modern Number Theory*, 2nd ed., Springer 1990,
  ch. 15 (Bernoulli numbers, Voronoi's congruence).
- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer 1997, §4.1 (generalised
  Bernoulli numbers and $L(\chi,1-n)$), Cor. 5.15 (parity of the trivial zeros).
- M. Eberl, *Kummer's congruence*, Archive of Formal Proofs, 2024 (untwisted congruence).
- H. Davenport, *Multiplicative Number Theory*, ch. 9 (functional equation, Gamma factor).

All cited from memory; none was re-opened for this rewrite.
