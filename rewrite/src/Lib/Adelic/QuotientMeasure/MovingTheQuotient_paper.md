# Lib/Adelic/QuotientMeasure/MovingTheQuotient — moving a quotient from one variable to the other

## Original goal
Let $R\subseteq G$ be a subgroup with left invariant measures $\nu$ on $R$ and $\mu$ on $G$, and let a
countable group $\Lambda$ act on both through a homomorphism $i:\Lambda\to R$. For a function
$F(s,x)$ on $R\times G$ that is invariant under the diagonal translations
$(s,x)\mapsto(i(l)s,\,i(l)x)$, the integral over $\Lambda\backslash(R\times G)$ can be written in two ways:

$$\int_{\Lambda\backslash G}\int_R F(s,x)\,d\nu(s)\,d\mu(x)=\int_{\Lambda\backslash R}\int_G F(s,x)\,d\mu(x)\,d\nu(s).$$

Quotients are integrated with a weight $\beta\ge0$ whose translates add up to one,
$\sum_{l\in\Lambda}\beta(i(l)x)=1$. The only later user is `New/Spanning/Unfolding/SeriesPeriod`,
which moves a period integral from one variable to the other in the unfolding of a theta series.
The file also records when an invariant function is integrable over a quotient, and that
$(s,x)\mapsto a(s)\,e(g s^{-1}x)$ is integrable on $R\times G$.

## What the rewrite does
Model: the picture of $\mathbb Z$ acting on $\mathbb R\times\mathbb R$ by $(s,x)\mapsto(s+n,x+n)$. A weight
of mass one along each orbit is a "soft fundamental domain".

1. **Weights are at most one.** If $\sum_l a(T_l y)=1$ and $T_1=\mathrm{id}$, the term $l=1$ gives
   $a(y)\le1$ (`le_one_of_tsum_eq_one`). So every weight is finite and $\mathrm{toReal}$ loses nothing.
2. **Exchange of weights** (`lintegral_weight_exchange`). Let maps $T_l$ preserve a measure $P$, with
   $T_{l^{-1}}T_l=\mathrm{id}$, and let $a,b$ be two weights of mass one along each orbit. For $g\ge0$
   constant on orbits,
   $$\int b\,g\,dP=\int b(y)\Big(\sum_l a(T_ly)\Big)g(y)\,dP=\sum_l\int b(y)a(T_ly)g(y)\,dP
   =\sum_l\int b(T_{l^{-1}}z)a(z)g(z)\,dP=\int a\,g\,dP.$$
   The steps are: insert $1$; exchange sum and integral (Tonelli for nonnegative terms); substitute
   $z=T_ly$ in each term, using invariance of $P$ and of $g$; exchange back; and sum $b$ along the
   orbit with $l\mapsto l^{-1}$.
3. **Same distribution** (`identDistrib_weight_exchange`). Applied to $g=\mathbf 1_S(F)$, step 2 says
   that the measures $bP$ and $aP$ give every invariant $F$ the same distribution, so $F$ has the
   same integral, and is integrable or not, for both.
4. **Moving the quotient** (`integral_cutoff_swap`). On $R\times G$ take $T_l(s,x)=(i(l)s,i(l)x)$,
   which preserves $\nu\times\mu$, and the two weights $a(s,x)=\beta(s)$, $b(s,x)=\beta(x)$. Step 3
   gives integrability of $\beta(x)F$ from that of $\beta(s)F$ and the equality
   $\int\beta(x)F=\int\beta(s)F$ over $R\times G$. Fubini on each side gives the two iterated integrals.
5. **Integrability over a quotient** (`IsCutoff.integrable_orbitMeasure_iff`): the chosen quotient
   measure and $\beta\mu$ give an invariant $f$ the same distribution (from `Basic`), and
   $\beta<\infty$ almost everywhere, so $f$ is integrable for the quotient iff $\beta f$ is for $\mu$.
6. **A sheared product** (`integrable_mul_comp_inv_mul`): for fixed $s$, $x\mapsto gs^{-1}x$ is a left
   translation, so $(s,x)\mapsto(s,gs^{-1}x)$ keeps $\nu\times\mu$; in the new coordinates the function
   is the product $a(s)e(y)$ of two integrable functions.

## Original vs. rewrite
| In the original | In the rewrite |
|---|---|
| Diagonal action of $\Lambda$ as a `MulAction` through `compHom` | explicit translations $T_l(s,x)=(i(l)s,i(l)x)$ |
| "the quotient integral does not depend on the cutoff" (cited from `Basic`) | direct unfolding: insert $1=\sum_l a(T_ly)$, substitute, resum |
| cutoffs $\beta(s)$, $\beta(x)$ for the counting measure on $\Lambda$ | weights of mass one along orbits, bounded by $1$ |
| shear by `skew_product` | the same change of variables, written as a left translation in each fibre |

Sorries: none. Nothing compiled.

## Sources
Standard unfolding of integrals over fundamental domains; N. Bourbaki, *Intégration*, ch. VII, §2
(cited from memory, not re-opened).
