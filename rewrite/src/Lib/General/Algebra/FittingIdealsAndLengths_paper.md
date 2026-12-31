# Lengths as staircases, Fitting ideals as minors

## Original goal
The Galois-cohomology part of the GRH proof bounds the size of certain finite spaces of solutions of linear equations (cocycles). The original file supplies the linear algebra: matrix-coefficient relations, sizes ("lengths") of finite modules over a ring like the $p$-adic integers, comparison of a size with the $p$-adic valuation of a determinant, and the zeroth Fitting ideal (the ideal of maximal minors).

## What the rewrite does
* A relation is a finite formal sum $\sum_\gamma f_\gamma c(\gamma)$ with matrices $f_\gamma$; cocycles are its solutions.
* The length of $S$ modulo $T$ is the largest $k$ admitting vectors $x_1,\dots,x_k\in S$ with $x_i\notin T+\langle x_1,\dots,x_{i-1}\rangle$. Linear maps that detect $T$ carry such staircases to staircases, which gives all monotonicity statements.
* Over $\mathbb Z_p$: if $p\,T\subseteq L'$ and any $m+1$ vectors satisfy a relation with a coefficient $1$, take the last coefficient not divisible by $p$ and solve for that vector: it was not a new step. So the length is at most $m$, and $tm$ after $t$ layers.
* $[O^n:MO^n]$ has valuation $v(\det M)$; solutions of $Mv\equiv0 \pmod p$ inject into $O^n/MO^n$ by $v\mapsto Mv/p$.
* Fitting ideal: rows $n_i+c_iv$ with $rv\in N$ are expanded by multilinearity; a term with two rows $v$ is a flat box (determinant $0$), one row $v$ costs the factor $r$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| `Module.length` of a quotient | staircase number (bridged by `relLength_eq_length`) |
| Smith-form bound on a kernel | injection into the lattice cokernel |
| Fitting ideal | span of determinants (unchanged) |

Open: the staircase/chain bridge; cokernel length $=v(\det)$ and the injection $v\mapsto Mv/p$; dual-lattice lemma; bound for solutions of all relations on $Z$; one row-scaling identity; one diagonal-matrix step; entrywise compatibility of a map with the matrix action; the final length-drop step.

## Sources
* [Stacks Project, Fitting ideals, tag 07Z6](https://stacks.math.columbia.edu/tag/07Z6)
* [M. Hochster, notes on minors and Fitting ideals](https://dept.math.lsa.umich.edu/~hochster/615W14/Minors.pdf)
* [M. Baker, Fitting ideals of modules](https://mattbaker.blog/2022/11/21/fitting-ideals-of-modules/)
