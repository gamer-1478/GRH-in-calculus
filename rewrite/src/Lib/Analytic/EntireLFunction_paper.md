# Lib/Analytic/EntireLFunction — twists, polar functions, logarithmic derivatives

## Original goal
(1) The twist $\chi\cdot(\tfrac{\cdot}{d})$ of a character mod $N$ by the Legendre symbol of an odd prime $d\nmid N$ is non-principal.
(2) `IsPolar E r`: the Laplace transform $\int_0^\infty E(v)e^{(1-s)v}dv$ of an error term $E$ ($|E|\le Ce^v$) continues
meromorphically with at most simple poles to the right of $0$, with residues $r(\rho)$. (3) For $\operatorname{Re}s>1$,
$\sum\chi(n)\Lambda(n)n^{-s}=-L'/L(s,\chi)$ written through the entire function `entireL χ`, and the residue of
$(\text{entireL}\,\chi)'/(\text{entireL}\,\chi)$ at $\rho$ equals the order of vanishing of $L$ at $\rho$.
These are the inputs to Landau's lemma and to the prime-sum/zero criterion.

## What the rewrite does
Same exports and statements, different arguments where Mathlib permits.
1. **Non-principality.** CRT gives $n\equiv1\ (N)$, $n\equiv a\ (d)$ with $a$ a non-residue, so the twist equals $-1$ at $n$;
   the trivial character has idempotent values, contradiction (`quadTwist_ne_one`).
2. **Laplace integrals.** Domination of $|E(v)e^{(1-s)v}|$ by $Ce^{(2-\sigma)v}$ (`integrableOn_laplace_of_abs_le`);
   $\int_0^\infty t^ke^{-st}dt=k!/s^{k+1}$ by induction on $k$, integrating by parts with $u=t^{k+1}$, $v=e^{-st}/(-s)$ on $(0,\infty)$ (boundary terms vanish at $0$ since $u(0)=0$ and at $\infty$ by exponential decay); base case $\int_0^\infty e^{-st}dt=1/s$ (`laplace_pow`, with `integrableOn_pow_mul_exp_neg`).
3. **Log derivative of $L$.** Orthogonality-free: $-L'/L$ is the Dirichlet series of $\chi\Lambda$; for $\chi=1$ the extra
   $1/(s-1)$ comes from $(s-1)\zeta_N(s)$ (`LSeriesHasSum_mul_vonMangoldt`).
4. **Order of vanishing from the local power series.** $f=(z-s)^ng$, $g(s)\ne0$, product rule gives
   $(z-s)f'/f=n+(z-s)g'/g\to n$ (`tendsto_sub_mul_deriv_div_analyticOrderNatAt`); specialised to `entireL χ`
   (which has no zero at $s=1$, so its order is finite).

## Original vs. rewrite
| original | rewrite |
|---|---|
| `logDeriv_mul`, `logDeriv_fun_pow` | explicit product rule in `HasDerivAt` |
| $k$th derivative of the moment generating function | induction on $k$ with integration by parts |
| log-derivative lemma specialised to `entireL` | general lemma for any analytic $f$ of finite order, then specialised |
Open: none. The decay `t^(k+1) e^{-st} -> 0` at infinity in `laplace_pow` is now proved: the norm is $t^{k+1}e^{-(\operatorname{Re}s)t}/|s|$, and a power loses to a decaying exponential (filled 2027-01-02, not yet compiled). `quadTwist_apply` is re-proved by splitting on `IsCoprime n (N d)` and treating each factor separately; the earlier moment-generating-function proof of `laplace_pow` is gone.

## Sources
Davenport, *Multiplicative Number Theory* (ch. 11–12); Montgomery–Vaughan, *MNT I* §1.1 (cited from memory).
