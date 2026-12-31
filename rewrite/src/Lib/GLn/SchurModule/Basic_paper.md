# Schur modules: semi-invariants, the Fock form and substitutions

## Original goal

Set up the objects used for algebraic weights of $\prod_\tau GL_{n_\tau}$ over an arbitrary commutative ring: polynomials in the entries of rectangular arrays $y$, minors of their first $h$ columns, the module $\nabla(\lambda)$ of Borel semi-invariants of weight $\lambda$, the pairing $P(\partial)F(0)$, the Schur matrix of the substitution $y\mapsto zy$, its Gram matrix and kernel.

## What the rewrite does

- A $h\times h$ minor is the signed volume of the projection of $h$ column vectors. A semi-invariant is a polynomial identity
$$f(yb)=\prod_{\tau,i} b_{\tau ii}^{\lambda_{\tau i}}\; f(y)$$
for upper triangular $b$ over every algebra: unchanged by column shears, scaling by powers under axis stretchings. $\nabla(\lambda)$ is now defined directly as the submodule of polynomials with this property.
- The pairing is the explicit coefficient sum $\langle P,F\rangle=\sum_\alpha \alpha!\,P_\alpha F_\alpha$ (monomials orthogonal, $\|y^\alpha\|^2=\alpha!$). Over $\mathbb C$ this is a Gaussian integral; over a general ring only the sum is used.
- A linear substitution and its transpose are adjoint: $\langle f(z\,\cdot),g\rangle=\langle f,g(z^{t}\cdot)\rangle$. Proof: by the chain rule $\partial_i\,[g(z^t y)]=\sum_j z_{ij}(\partial_j g)(z^ty)$, so multiplication by a variable is adjoint to differentiation on both sides; induct on the polynomial. One lemma gives both the statement for substitutions of variables and for row substitutions of arrays.
- The Schur matrix is the matrix of the linear map $f(y)\mapsto f(zy)$ between bases; composition of substitutions gives the multiplicative behaviour.

## Original vs. rewrite

| Object | Concrete model | Open sorries |
|---|---|---|
| Borel semi-invariants `nabla` | polynomials invariant under shears and homogeneous under stretchings, all algebras | 0 |
| pairing `jet` | $\sum_\alpha\alpha!P_\alpha F_\alpha$ | 0 |
| `fockPairing_linSubst`, `fockPairing_rowSubst` | adjoint = transpose, by the chain rule | 0 |
| Schur matrix `schur` | matrix of $f(y)\mapsto f(zy)$ | 0 |

All exported names and statements are unchanged.

## Sources

- [A Fischer type decomposition theorem from the apolar inner product](https://arxiv.org/pdf/2403.10400) (seen as a search result only): the Fischer product $p(\partial)\bar q(0)$, adjoint of multiplication is differentiation.
- [The apolar inner product and a Bombieri type inequality](https://arxiv.org/pdf/2403.10584) (search result only).
- The transpose-adjoint statement is proved here; no source was checked for it.
