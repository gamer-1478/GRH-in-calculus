# Hilbert 90, cup products and cyclic symbols by explicit cochains

## Original goal

$\Gamma=\mathrm{Gal}(\Omega/K)$ profinite, $\Omega^\times$ a discrete module. Provide: cup products of 1-cocycles and their sign rule; annihilators of biadditive pairings; descent from a subgroup of finite index; Hilbert 90; Kummer cocycles; and, for a character $\chi:\Gamma\to\mathbb Q/\mathbb Z$ with kernel $U$ and the symbol $(\chi,w)=[(g,h)\mapsto \mathrm{carry}(\chi g,\chi h)\,w]$:
(a) a class in $H^2(\Gamma,\Omega^\times)$ dies on $U$ iff it is $(\chi,w)$ with $w\in K^\times$;
(b) $(\chi,w)=0$ iff $w$ is a norm from $U$.

## What the rewrite does

**Descent and Hilbert 90.** The characters $b\mapsto q\,b$ of the $U$-fixed scalars, $q\in\Gamma/U$, are linearly independent (Artin). Descent: a linear form killing all invariant vectors kills all traces $\sum_q (qb)\,(q\,y)$, so by independence it kills $y$. Hilbert 90: for a cocycle $f$ trivial on $U$, some trace $t=\sum_q f(q)\,(q x)$ is non-zero and $f(g)\,g t=t$, so $f=\delta(t^{-1})$.

**(a), for any discrete module with $H^1(U,M)=0$.** Let $z$ be a 2-cocycle with $z|_{U\times U}=\delta c$. Subtract $\delta c$ (extended by zero). Then successively:

1. With coset representatives $r_g$ and $\beta(g)=z(g r_g^{-1},r_g)$, $z+\delta\beta$ vanishes on $U\times\Gamma$.
2. $v\mapsto z(g,g^{-1}vg)$ is a 1-cocycle of $U$; its primitives, transported along cosets, give $m$ with $z+\delta m$ vanishing on $U\times\Gamma$ and on $\Gamma\times U$. Now $z(g,h)$ depends only on the cosets.
3. Choose $\gamma\in Q=\Gamma/U$ with $\mathrm{carry}(\chi q,\chi\gamma)=1-[q=1]$ (largest fractional part) and put $\Phi(q)=z(q,\gamma)$, $s=\sum_q\Phi(q)$. Summing the cocycle identity shows $s$ is invariant. Let $n(q)$ be the least $k$ with $q\gamma^k=1$ and $B(q)=\sum_{k<n(q)}\Phi(q\gamma^k)$. Then $B(q)=\Phi(q)+B(q\gamma)$ for $q\ne1$, and summing gives $B(\gamma)=s$.
4. $e=z+\mathrm{carry}\cdot s-\delta B$ is a cocycle with $e(\cdot,u)=0$ and $e(\cdot,\gamma)=0$, hence $e=0$. So $[z]=(\chi,-s)$.

**(b).** If $\mathrm{carry}(\chi g,\chi h)\,w=\delta a$, Hilbert 90 on $U$ lets us assume $a|_U=0$; then $a$ lives on cosets with $U$-fixed values. Summing the relation at $(p,\gamma)$ over $p\in Q$ gives $(|Q|-1)w=\sum_p p\,a(\gamma)$, that is, $w=\sum_p p\,(w-a(\gamma))$: an explicit norm.

**Norm = field norm.** The map $q\mapsto q|_L$ from $\Gamma/U$ to $\mathrm{Hom}_K(L,\Omega)$ is injective, and surjective because every embedding lifts to an automorphism of $\Omega$.

## Original vs. rewrite

| Topic | Original | Rewrite |
|---|---|---|
| (a) | Shapiro's lemma, then a difference operator along a coset and Hilbert 90 | three normalisations of the cocycle and an explicit primitive $B$ |
| (b) | a cocycle in the induced module, Hilbert 90, Shapiro in degree 0 | Hilbert 90 on $U$ and one sum over cosets |
| Descent | span of characters is everything | a separating linear form |
| Hilbert 90 | through the descent lemma | direct trace with representatives |
| surjectivity in norm lemma | counting embeddings | lifting embeddings to $\Omega$ |
| annihilator | `ker` copied to a set | defined by its carrier |
| removed | private `hilbert90_funModule` | replaced by private lemmas on cocycles |
| sorries | | none (not compiled) |

All public statements are kept. The cochains for the sign rule and for the symbol of a character mod $n$ are canonical and agree with the original.

## Sources

* J.-P. Serre, *Local Fields* ([copy found by search](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf)), VIII.4, X.1, XIV.1: cyclic algebras and norms; cited from memory.
* [Cyclic algebras, Schur indices, norms, and Galois modules](https://ar5iv.labs.arxiv.org/html/math/0410536): $(\chi,b)=0$ iff $b$ is a norm; seen as a search result.
* Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, I.4-I.6; cited from memory.
