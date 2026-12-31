# Holomorphic functions on U(p,q) and the reproducing property of highest vectors

## Original goal
Show that certain functions on $G^\Phi$, $G=U(\mathrm{diag}\,\varepsilon)$, extend analytically to
matrices $hb$ ($b$ triangular) with $F(hb)=\prod_\tau \chi_{u_\tau}(b_\tau)F(h)$, where
$\chi_u(b)=\prod_i b_{ii}^{u_i}$; that products of principal minors and coefficients of highest
vectors are such functions; and that for them
$\int_K F(k)\overline{m_w(k)}\,dk=\|m_w\|^2F(1)$ over $K=G\cap U(n)$. This is the reproducing
property of the holomorphic discrete series, used to build the automorphic forms in the GRH argument.

## What the rewrite does
$G$ is the set of frames with Gram matrix $\mathrm{diag}(\varepsilon)$ for $\sum\varepsilon_i|x_i|^2$.

1. **Logarithm in $K$.** Choose $z$, $|z|=1$, not an eigenvalue of $k$, set $u=-\bar z k$ and take
   the Cayley transform $H=i(1-u)(1+u)^{-1}$, which is hermitian. In an orthonormal eigenbasis,
   $u=V\,\mathrm{diag}\frac{1+ih}{1-ih}V^*$ and $\frac{1+ih}{1-ih}=e^{2i\arctan h}$, so
   $X=V\,\mathrm{diag}\,i(\arg(-z)+2\arctan h_j)V^*$. It is a Lagrange polynomial in $H$, hence
   block diagonal. With the polar decomposition every $g$ is $e^Xe^Y$.
2. **Charts.** The inverse function theorem factors block diagonal $y$ near $1$ as
   (group element)(triangular).
3. **Complex differentiability.** If all derivatives along real rays come from a continuous family
   of complex linear maps $D$, integrate $D(tY)-D(0)$ along the segment.
4. **Triangular elements of $G$** are diagonal phases: induct on the columns of the frame, using
   $\sum_k\overline{t_{ki}}\varepsilon_kt_{kj}=\varepsilon_i\delta_{ij}$. Coefficients of highest
   vectors then satisfy a linear ODE along the torus, giving the factor $\chi_u(t)$.
5. **Circle means.** Near $1$, $d_sx=A(s)\,d_sb$ with $d_s=\mathrm{diag}(s^{o})$ and $A$ a
   polynomial curve with $A(0)=1$; the mean over $|s|=1$ is the value at $s=0$ (Cauchy). Both sides
   are analytic along analytic paths, so the identity holds on all of the group.
6. **Reproducing integral.** Average over the circle inside $K$ (Fubini) and apply step 5.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| continuous functional calculus logarithm of a unitary | Cayley transform, eigenbasis, $2\arctan$ |
| curve integral of a 1-form | segment integral and a norm bound |
| $t^{-1}=Jt^*J$ triangular on both sides | column by column orthogonality of the frame |
| discrete series coefficients | functions of matrix entries with a scaling law |

Open steps: none marked `sorry`. Steps 2, 3 (second half), 5 and 6 keep the original's strategy.

## Sources
- A. Koranyi, *A simplified approach to the holomorphic discrete series*,
  https://arxiv.org/abs/2312.16350 (seen as a search result).
- Harish-Chandra, *Representations of semisimple Lie groups IV-VI*, Amer. J. Math. 77-78 (cited by
  the original; not opened).
- A. Knapp, *Representation theory of semisimple groups*, 1986 (from memory).
