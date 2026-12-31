# The action $X\mapsto hXg^{-1}$ as a Kronecker matrix

## Original goal
The Weil representation is attached to a unitary group of a large space. A "dual pair" is a pair of
smaller unitary groups sitting inside it: $g\in U(S)$ and $h\in U(T)$ act on $m\times n$ matrices by
$X\mapsto hXg^{-1}$. The original file packaged this as a homomorphism $U(S)\times U(T)\to U(J)$ with
$J=T\otimes K^{T}$, $K=S^{-1}$. All later theta lifts use it.

## What the rewrite does
A matrix $X$ is the vector $\mathrm{vec}X$ of its entries. Then:

1. $(A\otimes B)\,\mathrm{vec}X=\mathrm{vec}(AXB^{T})$, by exchanging two finite sums.
2. $\operatorname{tr}(A\otimes B)=\operatorname{tr}A\,\operatorname{tr}B$ (the diagonal sum factors) and
   $\det(A\otimes B)=(\det A)^n(\det B)^m$.
3. If $g^{*}Sg=S$ and $SK=1$, then $g^{-1}Kg^{-*}=K$: invert the form identity and use that a one-sided
   inverse of a square matrix is two-sided.
4. So $(h\otimes g^{-T})^{*}(T\otimes K^{T})(h\otimes g^{-T})=(h^{*}Th)\otimes(g^{-1}Kg^{-*})^{T}=J$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| `kroneckerGL`, `U.kroneckerHom` | same definitions, on explicit matrices |
| action on matrices (docstring only) | `vecEntries`, `U.kroneckerHom_mulVec_vecEntries` |
| `map_kronecker` | entry-by-entry proof |

No sorries.

## Sources
None beyond standard linear algebra (vec trick, from memory).
