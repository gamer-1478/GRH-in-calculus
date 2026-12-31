# Characters of profinite groups as compatible residues

## Original goal
Characters $\chi:G\to\mathbb Q/\mathbb Z$ of a profinite group. They separate points of the abelianised
group, and every additive function of characters is "evaluation at a point". This is how reciprocity
(Artin) maps are built from their values on characters.

## What the rewrite does
An element of $\mathbb Q/\mathbb Z$ is a fraction mod 1, equivalently the phase $e^{2\pi ix}$; the
elements killed by $n$ are $\{b/n\}$, $b\in\mathbb Z/n$.

1. `ofZMod n b = b/n`: additive because the carry is an integer; injective because $0\le b/n<1$.
2. **Counting.** A character of a finite abelian group $A$ into $\mathbb Q/\mathbb Z$ is the same as a
   unit-phase character $A\to\mathbb C$ (values are $|A|$-th roots of unity), so there are $|A|$.
3. **Finite level.** A continuous $\chi$ takes finitely many values, so finitely many characters are
   all killed by one $N$.
4. **Duality at level $N$.** Put $\Phi(g)=(\chi(g))_{\chi\in S}$ and $\tau=(t(\chi))$. If $\tau$ is not a
   value of $\Phi$, a functional $w(x)=\sum c_\chi x_\chi$ ($c_\chi$ mod $N$) vanishes on all $\Phi(g)$ but
   not at $\tau$. Then $\sum c_\chi\chi=0$, so $w(\tau)=t(\sum c_\chi\chi)=0$, a contradiction.
5. Compactness gives one point for all characters.
6. Separation of closed subgroups: take an open subgroup $V$ avoiding the point, then a character of
   the discrete quotient.
7. Continuity: if all $\chi\circ f$ have open kernel, then by compactness finitely many equations
   $\chi(x)=1$ already force $x$ into a given neighbourhood of 1.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| dual of $\mathbb Z/n$ through roots of unity in abstract groups | complex phases, count of characters of $A$ |
| orders of a group and its dual compared | explicit coefficients $c_\chi\in\mathbb Z/N$ |
| finite index of open kernel | finitely many values |
| closed embedding into a product of discrete groups | finite subfamily of closed conditions |

No sorries. `ContinuousCocycles` (the definitions of $\mathbb Q/\mathbb Z$ and of characters) is still
imported from its original module name and has not been rewritten yet.

## Sources
- Pontryagin duality for finite abelian groups; G. Savin, notes, https://www.math.utah.edu/~savin/L4_6370.pdf
  (found by search; only the search summary was seen).
- L. Ribes, P. Zalesskii, *Profinite Groups*, §2.9 (cited from memory).
