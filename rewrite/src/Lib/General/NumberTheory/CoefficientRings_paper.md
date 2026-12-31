# ℓ-adic coefficient rings, and length as a logarithm

## Original goal
ℓ-adic lattices in the proof of GRH are taken over the "integers" of finite extensions of $\mathbb Q_\ell$: the set $O_K=\{x\in K: |x|_\ell\le1\}$. The file showed that each $O_K$ is a finitely generated compact $\mathbb Z_\ell$-module in which $x\mid y\iff |y|\le|x|$, that these rings grow together, and that the "length" of a finite module (how many times one can split off a simple piece) is controlled by its number of elements. Later files compare sizes of Selmer groups through these lengths.

## What the rewrite does
**Length is $\log_q$ of a point count.** Let $R$ have $q$ residues and uniformiser $\varpi$.
1. A nonzero Artinian module has $x\ne0$ with $\varpi x=0$: the chain $R\varpi^n y$ stops, $\varpi^n y = r\varpi^{n+1}y$, and $1-r\varpi$ is invertible.
2. The line $Rx$ has exactly $q$ points. Induction on the length gives $\#X=q^{n}$.
3. Hence $\mathrm{length}(X)=\log_q\#X$, and $\#X\le\#Y$ or $\#X\mid\#Y$ orders the lengths.

**Coefficient rings are sets of coordinate vectors.**
1. All conjugates of $x$ have the same absolute value. So if $|x|\le1$, the minimal polynomial $\prod(X-y)$ has coefficients of absolute value $\le1$, i.e. in $\mathbb Z_\ell$.
2. In a basis $b_i$ of $K$ the coordinate functionals are continuous, so on the unit disc $\ell^N\cdot$(coordinate) lies in $\mathbb Z_\ell$. Thus $O_K\subset\sum\mathbb Z_\ell\,\ell^{-N}b_i$ is finitely generated.
3. $x\mid y$ iff $y/x$ lies in the disc. So $O_K$ is totally ordered by divisibility, and $\ell$ is a nonzero non-unit: a discrete valuation ring.
4. $O_K=\{\sum c_ig_i: c\in\mathbb Z_\ell^n\}$ is a continuous image of a compact set.
5. Two rings lie in the ring of the compositum; a given $x$ with $|x|\le1$ lies in all large ones.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| induction on a composition series | peel off one vector killed by $\varpi$ |
| integral closure is a finite module | bounded coordinate vectors |
| spectral value of the minimal polynomial | product over equal-size conjugates in the unit disc |
| compactness of finite modules (library) | image of $\mathbb Z_\ell^n$ |

No sorries. Not compiled.

## Sources
- J.-P. Serre, *Local Fields*, Ch. II (cited from memory): extensions of complete valuations, finiteness of the ring of integers.
