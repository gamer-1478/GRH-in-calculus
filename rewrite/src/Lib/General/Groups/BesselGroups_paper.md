# Block triangular, Bessel, Levi and parahoric matrix groups

## Original goal
The matrix groups used for Bessel periods: in a hermitian space with basis
$e_1..e_\varrho$, a middle block, $e^*_1..e^*_\varrho$, the unipotent group $\mathsf U$ (unitary and block
unitriangular), its subgroup fixing the frame $(e_1,\dots,e_\varrho,z)$, Levi and parahoric subgroups of
$GL_k$, a Kronecker product and a unitary character of $\mathbb C$.

## What the rewrite does
Every group is a pattern on matrix entries.

1. $\{u : u_{ij}=\delta_{ij}\text{ on }r\}$: for products, $(x-1)y$ vanishes on $r$ term by term; for
   inverses, $u$ is block triangular with respect to the set $\{k: r(i,k)\}$, so $u^{-1}$ is too.
2. $d^{-1}ud=1+d^{-1}(u-1)d$ with a strictly upper triangular second term.
3. Determinant 1 from the identity diagonal blocks.
4. Levi subgroup = upper triangular and lower triangular at once.
5. The character `wave` $c\mapsto e^{c-\bar c}=e^{2i\,\mathrm{Im}\,c}$ is additive-to-multiplicative and
   has $\int_0^\pi e^{2it}\,dt=0$ over one period (new).

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| Levi as a copy of an "agrees with 1" group | intersection of two triangular groups |
| Kronecker product identities by automation | product of sums = sum over tuples |
| unitary character | phase of a linear form, with its period integral |

No sorries.

## Sources
- W. T. Gan, B. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values, and
  restriction problems*, https://people.math.harvard.edu/~gross/preprints/ggp9.pdf (Bessel subgroups;
  found by search, not opened).
