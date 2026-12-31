# Characters of finite groups as trace vectors

## Original goal
Character theory of a finite group $G$ as used for the representations of $GL_n$ over a finite field:
averages and the inner product $\langle f,h\rangle=\frac1{|G|}\sum_g\overline{f(g)}h(g)$, criteria for
a function to be an irreducible character or an integer combination of characters, and facts on
central idempotents of the group algebra $\mathbb C[G]$ (they act as orthogonal projections).

## What the rewrite does
A character is the vector $\big(\operatorname{tr}\rho(g)\big)_{g\in G}$ for matrices $\rho(g)$ with
$\rho(gh)=\rho(g)\rho(h)$. Sums are block diagonal matrices, products Kronecker products, conjugates
$\rho(g^{-1})^T$.

1. **Average of the matrices.** $P=\frac1{|G|}\sum\rho(g)$ satisfies $P^2=P$, so the average of a
   character is the rank of $P$, a natural number.
2. **Invariant inner product.** $H=\sum_a\rho(a)^H\rho(a)$ is positive definite and
   $\rho(g)^HH\rho(g)=H$. Hence $\rho(g^{-1})=H^{-1}\rho(g)^HH$ and $\chi(g^{-1})=\overline{\chi(g)}$.
3. **Eigenvalues.** $\rho(g)^N=1$, so every eigenvalue is a root of unity; thus $\chi(g)$ is an
   algebraic integer and $|\chi(g)|\le\chi(1)$.
4. **Matrix blocks.** Using $\mathbb C[G]\cong\prod_iM_{d_i}(\mathbb C)$: for a class function $\varphi$
   the matrix $\sum_z\varphi(z)\rho_i(z^{-1})$ is scalar. Computing the trace of left multiplication
   in the group basis and in the matrix-unit basis gives $\sum_id_i\operatorname{tr}a_i=|G|\,a(1)$, and
   hence the expansion $\varphi=\sum_i\langle\chi_i,\varphi\rangle\chi_i$.
5. **Criteria.** With Parseval, a class function of norm one with a nonzero integer coefficient on
   some $\chi_i$ and $\mathrm{Re}\,f(1)\ge0$ equals $\chi_i$.
6. **Central idempotents.** $|G|e(g)$ is (dual to) the trace of translation on the image of
   multiplication by $e$, so it is a character of dimension $\le|G|$ and $|e(g)|\le1$. Then
   $\overline{e(t)}=e(t^{-1})$, the convolution operator $P_e$ is self-adjoint and idempotent, so
   $\|P_ef\|^2=\langle f,P_ef\rangle\le\|f\|\,\|P_ef\|$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| character of an object of the category of representations | trace of explicit matrices |
| dimension of invariants | rank of the average matrix |
| decomposition on cyclic subgroups | positive definite form and eigenvalues |
| characters of dual blocks | traces of the blocks themselves |
| $|G|e$ a character via coefficient integrality | trace on the image of the projection |
| orthogonal projection onto a subspace of $\ell^2$ | two-line Cauchy–Schwarz estimate |

No sorries. Wedderburn's decomposition is used from Mathlib.

## Sources
- MIT 18.702 notes (averaging a form; orthogonality), https://ocw.mit.edu/courses/res-18-012-algebra-ii-student-notes-spring-2022/mit18_702s22_lec4.pdf
  (found by search; only the search summary was seen).
- J.-P. Serre, *Linear Representations of Finite Groups*, §§2, 6 (cited from memory).
