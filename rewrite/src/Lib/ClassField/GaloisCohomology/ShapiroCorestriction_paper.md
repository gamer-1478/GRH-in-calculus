# Shapiro's lemma and corestriction as functions on a finite coset set

## Original goal

$\Gamma$ compact, $U$ open, $M$ a discrete $\Gamma$-module. Provide: characters of cyclic quotients; the parts of Shapiro's lemma for $H^0,H^1,H^2$ of the induced module; the norm $H^0(U,M)\to H^0(\Gamma,M)$ with the projection formula for the symbols $(\chi,w)\in H^2$; "a class dying on $U$ is killed by $[\Gamma:U]$"; and a criterion that lifts membership in a subgroup $S\subset H^2(\Gamma,M)$ through steps of prime index.

## What the rewrite does

Everything is a statement about functions $F:\Gamma/U\to M$ with $(gF)(x)=gF(g^{-1}x)$.

* Restriction to $U$ is evaluation at the coset $U$; the norm is $\sum_x F(x)$.
* Choose representatives $s_x$ with $s_U=1$ and set $t(x,g)=s_x^{-1}g\,s_{g^{-1}x}\in U$.
* **$H^1$.** If $F(u)(U)=um-m$, the cocycle rule applied to $s_x\,t=g\,s_{g^{-1}x}$ shows $F=\delta n$ with $n(x)=s_x m-F(s_x)(x)$.
* **$H^2$.** For any 2-cocycle, $F(g,h)(x)=s_x F\big(t(x,g),t(g^{-1}x,h)\big)(U)+\delta\beta(g,h)(x)$ with $\beta(g)(x)=F(g,s_{g^{-1}x})(x)-F(s_x,t(x,g))(x)$. This homotopy identity follows from three cocycle relations. If the first term on $U$ is $\delta c$, the spread-out term is $\delta\big(s_x c(t(x,g))\big)$.
* **Index.** Injectivity makes the class in the induced module the constant one; the sum of a constant function is $[\Gamma:U]$ times it.
* **Torsion symbols.** If $k\chi=0$ on $U$, the integers $n(a)=k\{a\}$ ($\{a\}\in[0,1)$) satisfy $k\cdot\mathrm{carry}(\chi g,\chi h)=n(\chi h)-n(\chi gh)+n(\chi g)$, an explicit primitive of $(\chi,kr)$.
* **Prime steps.** For $Q=\Gamma/W$ and a prime $l$, induction on $n\le v_l(|Q|)$ produces a subgroup of order $l^n$ (Sylow) on whose preimage $\alpha-s$ dies. At the top the index is prime to $l$ and kills $\alpha$ mod $S$, so $l$ does not divide the order of $\alpha$ in $H^2/S$.

## Original vs. rewrite

| Topic | Original | Rewrite |
|---|---|---|
| cyclic quotient character | through a $\mathbb Z/n$-cocycle | direct isomorphism with $\frac1n\mathbb Z/\mathbb Z$ |
| $H^1$ injectivity | quotient lift | explicit primitive from representatives |
| $H^2$ injectivity | one cochain verified in place | separate homotopy identity, then the coboundary (the total cochain is the same, it is canonical) |
| torsion symbols | additivity of the symbol in both variables | explicit integer primitive |
| prime steps | maximal subgroup among good ones | induction on the exponent of $l$ |
| added | | `sum_funModule_apply` |
| sorries | | none (not compiled) |

All original names and statements are kept.

## Sources

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, I.5-I.6 (induced modules, Shapiro, cores∘res = index); cited from memory.
* [Shapiro's lemma](https://en.wikipedia.org/wiki/Shapiro%27s_lemma); cited from memory.
