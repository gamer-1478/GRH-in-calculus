# Integral matrices and lattices

## Original goal
Over the finite adeles $\mathbb A_f$ with integral subring $O$: diagonalise any matrix by integral row
and column operations, deduce that spherical Hecke operators commute and have the expected adjoints,
and set up lattices, indices, principal congruence subgroups of unitary groups and unimodular forms.
A last lemma produces a common vector of two flags.

## What the rewrite does
1. A *valuation pair*: any $a,b$ are multiples of $(1-e)a+eb$, $e^2=e$. Pivots from different
   integral changes of basis can be patched, so some pivot divides every entry.
2. Elimination by the explicit shears $1-c\,e_p^T$, $1-e_p r^T$ leaves (pivot) ⊕ (Schur complement);
   induction on the size gives $y=k\,\mathrm{diag}(d)\,k'$.
3. From this, $g^T\in K g K$. Hence bi-invariant functions are transpose invariant, the adjoint of
   $f$ is $\overline{f(g^{-1})}$, and convolution is commutative (permutation
   $q\mapsto xb\,q^{-T}$ of cosets).
4. Congruence subgroup closure from $xy-1=x(y-1)+(x-1)$ and $x^{-1}-1=-x^{-1}(x-1)$.
5. Duality step: if no row vector separates $PX-P'Y$ from the span of the free columns, it lies in
   that span.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| block matrices reindexed for elimination | rank-one shears |
| adelic lattices | column spans of matrices over $O$ |
| level group as a copy of an abstract congruence group | defined by its two entry conditions |

Open steps: none (`sorry` count 0; not compiled).

## Sources
- M. Gehrmann / derived-Hecke notes on Gelfand's trick, <https://arxiv.org/pdf/2008.02235> (search result).
- Notes on $\mathrm{GL}_n$ over a local field, <https://people.maths.ox.ac.uk/newton/week1.pdf> (search result).
- I. Kaplansky, *Elementary divisors and modules*, 1949; T. Tamagawa 1963; cited from memory.
