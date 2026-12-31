# Twisted lattices

## Original goal
This is the central lower bound of the reduction. A space $V$ of forms is mapped by many "twisted"
maps $\Theta_\xi$, each with its own notion of integral vector. For independent forms
$y_1,\dots,y_n$ (long forms) and short integral $z_1,\dots,z_{n'}$ completing a basis, one shows
$$c+2\delta+n'(b_{\rm short}+b_{\rm denom})+b_{\rm volume}\ge0,$$
where $c$ bounds the covolume of $y$, $\delta$ its denominators, and the other terms the sizes and
denominators of $z$ and the change of volume under $\Theta_\xi$.

## What the rewrite does
Everything is matrices. $V$ has coordinates in $\mathbb C^N$; $\Theta_\xi$ is a matrix; $G_\xi$ a
positive hermitian matrix ($G_1$ rational); the integral vectors at $\iota$ are
$\mathtt{frame}_{\xi,\iota}\,c$ with $|\iota c_j|\le1$.

1. **Integrality.** If the Gram matrix of the frame columns is integral, so are all inner products
   $x^*G_\xi x'$ of integral vectors, hence every Gram determinant of integral families:
   $|\overline{\det u'}\cdot\det \mathrm{Gram}_\xi\cdot\det u|_\iota\le1$.
2. **Local bound.** Using $\mathrm{diag}(u,\gamma I)$, the number $|\gamma|^{2n'}\mathrm{Gram}_\xi(y,z)$
   has at most $2\delta_l$ powers of $l$ in its denominator.
3. **Volume factorisation.** $\mathrm{Gram}_\xi(y,z)=Z(\xi)\,|\det C|^2$, $C$ the coordinate matrix of
   $(y,z)$, $Z(\xi)=\det\Theta_\xi^*G_\xi\Theta_\xi$. So $\mathrm{Gram}_1$ is independent of the prime:
   it equals (local term) $\cdot|\gamma|^{-2n'}\cdot Z(1)/Z(\xi_\iota)$, and heights add.
4. **Size at infinity.** $\sigma\,\mathrm{Gram}_1$ pairs two conjugate families; Cauchy–Schwarz for
   determinants, then Fischer and Hadamard, give $\le e^{c+n'b_{\rm short}}$.
5. **Product formula.** $\mathrm{Gram}_1\ne0$, so height $\ge -\log$ size, which is the claim.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| inner product spaces `Space ξ`, maps `Θ_ξ` | `ℂ^{Row ξ}`, matrices `Θ ξ`, forms `G ξ` |
| abstract `𝒪_ι`-submodules | span of columns of `frame ξ ι` |
| `norm_inner_le_one` as an axiom | theorem from integrality of finitely many matrix entries |
| valuation ring via `ℂ_l` | `{x : ‖ι x‖ ≤ 1}` |
| $\det(\Theta^*\Theta)$ in an orthonormal basis of $V$ | $\det(\Theta^*G\Theta)$ in the fixed coordinates (only ratios are used) |
| `det_gram_comp` | multiplicativity of determinants |

No sorries. Uses `formGram`, Hadamard, Fischer and the determinant Cauchy–Schwarz from
`Lib.General.LinearAlgebra`.

## Sources
- J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. IHÉS 93 (2001).
- M. Laurent, *Linear forms in two logarithms and interpolation determinants*, Acta Arith. 66 (1994).
- É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*,
  <https://arxiv.org/abs/math/0605408>.
- E. Bombieri, W. Gubler, *Heights in Diophantine Geometry*, Cambridge, 2006.
