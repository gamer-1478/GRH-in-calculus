# Counting subspaces, fibre sums, and Schur polynomials

## Original goal
A library file with three tools used later in the proof of GRH:
1. the q-binomial theorem as a sum over subspaces of $\mathbb F_q^n$ (it evaluates Hecke polynomials);
2. regrouping a finite sum by the fibres of a map (used in trace formula computations);
3. Schur polynomials without division, and three facts that extract their values when a linear functional vanishes on certain products (used to show that a weight occurs).

## What the rewrite does

**Counting.** Define $[d,j]_q$ by $[d,0]=1$, $[0,j{+}1]=0$, $[d{+}1,j{+}1]=q^{j+1}[d,j{+}1]+[d,j]$.

- Induction on $d$ gives $[d,j]\prod_{i<j}(q^j-q^i)=\prod_{i<j}(q^d-q^i)$.
- The same recursion gives $F_{d+1}(X)=(1-X)F_d(qX)$ for $F_d(X)=\sum_j[d,j](-X)^jq^{\binom j2}$, hence $F_d(X)=\prod_{i<d}(1-q^iX)$.
- Independent $j$-tuples in $\mathbb F_q^d$ number $\prod_{i<j}(q^d-q^i)$, and each $j$-dimensional subspace carries $\prod_{i<j}(q^j-q^i)$ of them. So there are exactly $[d,j]_q$ subspaces of dimension $j$.
- Grouping subspaces of $W$ by dimension gives $\sum_{U\le W}(-X)^{\dim U}q^{\binom{\dim U}2}=\prod_{i<\dim W}(1-q^iX)$.

**Fibres.** If $D\ne0$, the sum of $F$ over the image equals $\sum_t F(\psi t)/\#\text{fibre}=\sum_t G(t)/D=0$. If $D=0$, each $F(\psi t)$ vanishes.

**Schur polynomials.** Let $C$ be the companion matrix of $X^a+\sum c_kX^k$. Then $s_l$ is $\det\big(C^{l_1}e_0,\dots,C^{l_a}e_0\big)$, a polynomial in the $c_k$.

- If $p(r_i)=0$, then $(1,r_i,\dots,r_i^{a-1})$ is a left eigenvector of $C$: $VC=\operatorname{diag}(r)V$ with $V_{ij}=r_i^j$.
- Hence $VC^n=\operatorname{diag}(r^n)V$, and reading column $0$ gives $s_l(r)\det V=\det(r_i^{l_j})$ over any commutative ring.
- Cofactor expansion gives $\sum_i\det(M\text{ with row }i\text{ multiplied entrywise by }d)=\det M\cdot\sum_jd_j$.
- Lagrange interpolation shows $\det V(\dots,Xr_i,\dots)=L_i(Xr_i)\det V$. With the previous two points this gives $\sum_iL_i(Xr_i)\,s_l(r_1,\dots,Xr_i,\dots,r_a)=s_l(r)\sum_jX^{l_j}$.

**Independence of embeddings.** A polynomial that vanishes at $(Mn_i)_i$ for all integer vectors $n_i$, where $M$ has a right inverse, is zero: substitute, use that a polynomial vanishing on $\mathbb N^k$ is zero, then substitute back. Apply this with $M_{\sigma k}=2\sigma(\omega_k)$, the conjugates of an integral basis.

**Coefficient extraction.** Put $e_{\sigma k}(j)=$ coefficient of $z^k$ in $\prod_{t\in x(j,\sigma)}(1-zt)$. The hypothesis says that the polynomial $P(y)=\sum_d L\big(\prod e_{\sigma d(i,\sigma)}\big)y^d$ vanishes at $y=c(\alpha)$ for all $\alpha$. Algebraic independence forces $P=0$, so every coefficient is $0$. Each $q_\sigma(\text{coefficients})$ is an integer combination of products of at most $\#\iota$ of the $e_{\sigma k}$ (pad with $e_{\sigma0}=1$), so $L$ kills the product over $\sigma$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| induction along a chain of hyperplanes | Pascal recursion and counting bases |
| remainders of $X^{l_j}$ modulo a generic monic polynomial | powers of the companion matrix |
| specialisation of the generic monic polynomial | left eigenvectors of the companion matrix (no domain needed) |
| row-replacement and permutation expansion | cofactor identity for $\sum_i\det$ |
| products of submodule powers | coefficients of an explicit polynomial |

Open steps: none marked `sorry` (nothing has been compiled).

## Sources
- A. Prasad, *Counting subspaces of a finite vector space*, https://arxiv.org/abs/1006.2193
- P. J. Cameron, notes on the q-binomial theorem, https://webspace.maths.qmul.ac.uk/p.j.cameron/ec/l5.pdf
- W. Y. C. Chen, J. D. Louck, *The combinatorial power of the companion matrix*, Linear Algebra Appl. 232 (1996), https://portal.mardi4nfdi.de/wiki/Publication:1906799 (background; only the record was seen)
