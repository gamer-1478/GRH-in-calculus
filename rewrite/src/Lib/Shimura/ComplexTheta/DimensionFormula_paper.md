# Theta series, Frobenius' dimension formula, base points

## Original goal
For data $(B,\chi)$ with positive form, $E(u,iu)>0$: nonzero theta functions exist, their space $\Theta$ has $(\dim\Theta)^2=[L^\vee:L]$, the translations by the dual lattice $L^\vee$ act irreducibly, multiples $n\ge2$ have no common zero, and a canonical choice of multiplier gives a Heisenberg law. These give the projective embeddings used later.

## What the rewrite does
**Convergence.** $\operatorname{Re}B(x,T_bx)\ge c\|x\|^2$, so near the parameter every term is at most $Ce^{-\|l\|}$, and $\sum_{l\in L}e^{-\|l\|}<\infty$ (compare with $n!\,\|l\|^{-n}$). Differentiate under the sum.

**Existence.** With the gauge $S(u,v)=\tfrac i2(B(iu,v)+iB(u,v))$, the form $B+S$ is hermitian. The series $K(x,y)=\sum_l e^{B(x,y-x+l)-B(l,y)-B(l,l)/2}/\chi(l)$ is a theta function in $y$; on the diagonal it is a Fourier series on $V/L$ with constant coefficient $1/\chi(0)\ne0$. Removing the gauge gives $f\ne0$.

**Reproducing pairing.** Let $P_{f,g}(b)=e^{S(b,b)/2}\int_{V/L}\overline{T_xf(0)}\,T_xg(b)\,dx$. It is holomorphic in $b$, and shifting $x$ by $b$ shows $P_{f,g}(b)=\overline{P_{g,f}(-b)}$. A function both holomorphic and antiholomorphic is constant, so $P_{f,g}(b)=P_{f,g}(0)$. (The original used Liouville on $e^{-\overline{P}P}$.)

**Upper bound.** For independent $s_1,\dots,s_n$, suppose $\sum_iP_{T_as_i,t_i}(0)=0$ for all $a\in L^\vee$. Then by constancy all Fourier coefficients of $x\mapsto\sum_i\overline{T_xt_i(0)}\,T_xs_i(b)$ vanish, hence $\sum_i\overline{t_i(y)}s_i=0$, so $t=0$. Thus $n^2\le[L^\vee:L]$.

**Lower bound.** For $a\in L^\vee\setminus L$, conjugating $T_a$ by some $T_y$ multiplies it by a phase $\ne1$, so $\operatorname{tr}T_a=0$. Hence the $T_q$, $q\in L^\vee/L$, are orthogonal for $\operatorname{tr}$ and independent: $[L^\vee:L]\le n^2$. Equality gives spanning, irreducibility and Schur's lemma.

**Base points.** $T_a(f^{n-1})\cdot T_{-(n-1)a}f$ has the right type; entire functions have no zero divisors, so some $a$ makes it nonzero at $z$.

**Canonical multiplier.** $\chi_b(x)=e^{\pi iE(bx,x)}$ with $b+b^*=1$; completing the exponent gives $N_xN_y=e^{2\pi iE(bx,y)}N_{x+y}$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| homogenised bound on a sphere for convergence | coercivity constant and completed square |
| Liouville argument for the pairing | holomorphic and antiholomorphic, hence constant |
| independence by common eigenvectors of conjugations | orthogonality under the trace form |

No sorries (not compiled).

## Sources
- G. Frobenius, Crelle 97 (1884) (cited from memory).
- Birkenhake–Lange, *Complex Abelian Varieties*, 3.2.7, 4.1.5, 6.4 (cited from memory).
- D. Mumford, *Tata Lectures on Theta III*, Heisenberg groups (cited from memory).
- D. Bump, A. Pekker, *On the dimension of theta functions*, Proc. AMS 130 (2002) 3473–3481 (title seen only in a reference list in a search result).
- C.-L. Chai, *The Riemann theta function* (search summary only): https://www2.math.upenn.edu/~chai/papers_pdf/riemann-theta.pdf
