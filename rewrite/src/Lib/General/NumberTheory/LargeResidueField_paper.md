# Coefficient rings with a large residue field

## Original goal
Given the ring of integers of a finite extension of $\mathbb Q_\ell$ and a constant $c$, find a larger one whose residue field has more than $c\cdot e+1$ elements, $e$ the ramification index. The Selmer-group arguments need this room to choose generic points.

## What the rewrite does
Adjoin $\zeta$ of order $\ell^k-1$.
1. **Degree at most $k$.** The product $\prod_{j<k}(T-\zeta^{\ell^j})$ is only cyclically rotated by each symmetry $\zeta\mapsto\zeta^{\ell^m}$, so its coefficients lie in $\mathbb Q_\ell$, and $\zeta$ is a root.
2. **Ramification.** The constant term of a minimal polynomial is a product of equal-size conjugates; hence $|x|^{d}\le|\ell|$ for $|x|<1$, and $e\le$ degree $\le d_0k$.
3. **Residues.** $\prod_{0<i<m}(1-\zeta^i)=m$ is a unit for $\ell\nmid m$, so the $m=\ell^k-1$ powers of $\zeta$ are distinct residues.
4. **Growth.** $(ak+2)/\ell^k\to0$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| spectral norm formula | product of conjugates |
| count of conjugates in a root set | rotation-invariant polynomial |
| divisibility $\zeta^j-1\mid m$ | product formula |
| $(j+1)^2\le\ell^{2j}$ | limit of $k/\ell^k$ |

No sorries. Not compiled.

## Sources
- J.-P. Serre, *Local Fields*, Ch. IV (cited from memory): unramified extensions by roots of unity.
