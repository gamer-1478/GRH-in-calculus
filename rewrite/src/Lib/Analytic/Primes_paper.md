# Lib/Analytic/Primes — primes $\equiv1\bmod M^k$ with $\log p$ in a prescribed window

## Original goal
For $4\mid M$ and $A$ fixed and $W$ large there is a prime $p\equiv1\pmod{M^k}$ with $\log p\in[U,U+W]$, uniformly in $1<k$, $M^k\le W^A$, $W\le U\le W^A$ (`exists_prime_modEq_one_log_mem`). Also $n\le\varphi(n)(2\log n+1)$ (`le_totient_mul_log`). This supplies the auxiliary primes used when the data of the main argument are constructed.

## What the rewrite does
1. **Totient bound.** For a set $S$ of integers $\ge2$, $\prod_{p\in S}(1-1/p)\ge1/(1+\#S)$: remove the *largest* element $b$ (induction `induction_on_max`); since $S\subseteq[2,b-1]$ we have $b\ge\#S+2$, which is exactly what $(1-1/b)\ge\frac{m+1}{m+2}$ needs. Then $j=\#\{p\mid n\}$ satisfies $2^j\le n$, so $j\le2\log n$.
2. **Uniform zero-free disc.** A character mod $M^k$ with $\chi^2=1$ is trivial on units $\equiv1\ (M^2)$ (they are squares: Hensel for $c^2+c=y$ over the nilpotent ideal $(M)$), so it comes from $M^2$ and has the same $L$-function; the finite set of characters mod $M^2$ has $|\mathrm{regularL}|\ge1/l$ near $1$, and the finished zero-free region (`norm_logDeriv_entireL_le`) gives $|\frac{L'}{L}(s)|\le X$ on $|s-1|\le1/X$, uniformly in $k$.
3. **Orthogonality.** $\sum_n\Lambda(n)[n\equiv1\,(q)]n^{-1-z}=\frac{1-z\sum_\chi L_\chi'/L_\chi(1+z)}{\varphi(q)\,z}$ (`hasSum_residueClass_one`), so $F(z)=\frac{1-z\sum_\chi L'_\chi/L_\chi(1+z)}{\varphi(q)}$ is analytic with $|F|\le2$ on $|z|\le1/X$.
4. **Newman's circle bound** on the tail. The kernel $\exp(2-Uz-X(1+Xz)^2/4)$ shifts the cut $U$ by some $t\in[0,X^2]$ on $|z|=1/X$ (`exists_shift_le_re_exponent`); with nonnegative coefficients and a window in which $a_n\le b_n$ ($b_n=\Lambda(n)[n\text{ not prime}]$, summable at $3/4$ since $\psi-\theta=O(\sqrt x)$) one gets $|F-zP|\le3U e^{E}$ on the circle (`norm_sub_mul_sum_term_le`).
5. **Contradiction** with Cauchy's estimate at $z=0$, where the size is $e^{X/4-2}/\varphi(q)>3U$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| `div_add_card_le_prod_one_sub_inv`, induction removing the least element with a parameter $a$ | `prod_one_sub_inv_ge`, induction removing the largest element (name and form changed; used only inside the file) |
| Hensel step inline in `factorsThrough_sq_of_sq_eq_one` | separate `exists_sq_eq_of_sub_one_mem` |

Open (7 sorries): the Hensel lemma for squares, the two $\chi^2=1$ reductions, `eventually_norm_logDeriv_entireL_le_near_one`, the majorant lemma `norm_le_of_term_le_majorant`, the circle bound `norm_sub_mul_sum_term_le`, and the final Cauchy comparison in `exists_prime_modEq_one_log_mem`. Same exports as the original except `div_add_card_le_prod_one_sub_inv` (removed; replaced by `prod_one_sub_inv_ge`).

## Sources
- D. J. Newman, *Analytic Number Theory*, GTM 177, 1998, Ch. VII (from memory).
- H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I*, 2007, Cor. 11.19 (from memory).
