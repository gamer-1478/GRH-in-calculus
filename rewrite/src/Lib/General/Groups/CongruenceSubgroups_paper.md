# Integral, congruence and unitary matrix groups

## Original goal
The matrix groups of the whole proof: $GL_n(O)$ for a subring $O$, its congruence subgroups, and the
unitary group $U(J)=\{g : g^HJg=J\}$, with the topological facts needed to integrate over them
($U(J)$ closed, locally compact; the complex unitary group compact; Haar measure on matrices). The
file also collects small facts on reindexing sums, compactness and integrability.

## What the rewrite does
Each group is an explicit set of matrices cut out by conditions on entries.

1. $GL_n(O)$ = invertible $g$ with all entries of $g$ and $g^{-1}$ in $O$. Closure under products is
   closure of $O$ under sums and products.
2. The level-$M$ group: in addition $(g-1)_{e(i),j}\in M$. Closure uses the two identities
   $ab-1=(a-1)b+(b-1)$ and $a^{-1}-1=-(a-1)a^{-1}$.
3. Over $\mathbb Z$, level $N$ is the kernel of reduction mod $N$, so its index is at most
   $\#GL_n(\mathbb Z/N)$ (`index_ker_reduceGL_le`, new).
4. $U(J)$ is the zero set of $M^HJM=J$. For invertible $J$ the inverse is the continuous formula
   $J^{-1}M^HJ$, so $U(J)$ is homeomorphic to this closed set (`U.homeomorphFormSet`) and embeds as
   a closed subset of matrices.
5. For $J=1$ every column is a unit vector, so $|g_{ij}|\le1$: the group lies in a compact box and is
   compact.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| $GL_n(O)$ as the image of $GL_n(O)\to GL_n(R)$ | entry conditions on $g$, $g^{-1}$ |
| closed embedding through the graph of $g\mapsto g^{-1}$ | homeomorphism with a zero set of equations |
| compactness through a preimage of a matrix ball | closed and bounded in $\mathbb C^{n^2}$ |
| no index statement | index bound by counting matrices mod $N$ |

No sorries.

## Sources
Elementary linear algebra; no external source used.
