# Minors as volumes

## Original goal
For an invertible complex matrix $x$ and integer weights $w_i$, study
$m_w(x)=\prod_{t\in\mathbb Z}\Delta_t(x)/(\det x)^{[t\le0]}$, where $\Delta_t$ is the principal minor
on $\{i: w_i\ge t\}$. These functions are highest-weight coefficients used in the discrete-series
computations. The file also proves Fischer, Hadamard, Cauchy–Binet and a Laplace expansion.

## What the rewrite does
Each $\Delta_t$ is read as the signed volume of a parallelepiped projected on coordinate axes.
1. For $a\le w_i\le b$: $m_w=(\det x)^a\prod_{a<t\le b}\Delta_t$, by splitting a finite product.
2. $m_{-w}(x)=m_w(x^{-1})$ by reflecting levels $t\mapsto 1-t$ (Jacobi on each level).
3. Raising the top part of $w$ by 1 inserts one new level; induction gives the power $\Delta_p^c$.
4. Triangular matrices: only the identity survives in the Leibniz sum; $b^{-1}$ is triangular because
   $X\mapsto bX$ is injective, hence surjective, on triangular matrices.
5. Fischer: Schur complement $\det z=\det A\,\det(D-B^*A^{-1}B)$ and monotonicity of $\det$.
6. Hadamard: normalise the diagonal to 1; eigenvalues sum to $k$ and $\lambda\le e^{\lambda-1}$.
7. Cauchy–Binet: expand each column in coordinates; repeated rows give 0; the rest are increasing
   tuples times permutations.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| exterior power and its basis | sum over tuples of row indices |
| Ostrowski–Taussky for Fischer | Schur complement |
| induction with Fischer for Hadamard | eigenvalues and the exponential inequality |
| gap-closing reindexing | insertion of one level at a time |

Open steps: none (`sorry` count 0; not compiled).

## Sources
- T. Konstantopoulos, *A multilinear algebra proof of the Cauchy–Binet formula*, 2013,
  <https://arxiv.org/abs/1305.0644>.
- R. Horn, C. Johnson, *Matrix Analysis*, §7.8 (Fischer, Hadamard); cited from memory.
