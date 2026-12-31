# Block matrices

## Original goal
For an inclusion of index sets $u:r\hookrightarrow n$: the embedding $g\mapsto\mathrm{diag}(g,1)$,
extension of independent columns to an invertible matrix, the block parabolic subgroups and their
indices over finite fields, and properness and norms of block embeddings of unitary groups. These are
the bookkeeping behind the induction on ranks.

## What the rewrite does
1. Two entry formulas for $PA$, $P=$ inclusion matrix: rows in the image of $u$ read $A$, other rows
   vanish. All block identities follow entrywise.
2. Column extension: put the given columns at $u(j)$ and a basis of a complement elsewhere.
3. The parabolic is "lower left block zero"; its upper left block is a surjective homomorphism with
   kernel the stabiliser of $e_{u(j)}$, giving the index formula.
4. Counting independent frames: $\prod_{i<r}(q^n-q^i)=q^{nr}\prod_{n-r<i\le n}(1-q^{-i})$ by
   induction.
5. $\|\mathrm{diag}(x,b)\|=\max(\|x\|,\|b\|)$ from $\|Dv\|^2=\|xv_1\|^2+\|bv_2\|^2$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| isomorphism of ranges extended to an automorphism | explicit column matrix |
| isometry of C*-algebras | Pythagoras in coordinates |

Open steps: none (`sorry` count 0; not compiled).

## Sources
- Standard count of independent frames over $\mathbb F_q$ (e.g. R. Stanley, *Enumerative
  Combinatorics* vol. 1, ch. 1); cited from memory.
