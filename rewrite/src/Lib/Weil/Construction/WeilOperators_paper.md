# Weil operators: composition, unitarity, products, coordinate changes

## Original goal
For a group $G$ moving the points of $W$ while preserving the phase $\beta$ and Haar measure, build
operators $\omega(g)$ with $\omega(g)\rho_x=\rho_{gx}\omega(g)$ and
$\omega(g)\omega(h)=c(g,h)\,\omega(gh)$, preserving the inner product. Later files show $c=1$ for
unitary groups and use $\omega$ to build theta functions. The file also gave tensor products for
$W=W_1\times W_2$, a bound for lattice sums (Wiener), and transport along changes of coordinates.

## What the rewrite does
$$(\omega(g)v)(x)=\Delta(g)\int v(y)\,\beta(gy,x)\,e(x-gy)\,dy .$$

- **Composition.** $S=\omega((gh)^{-1})\omega(g)\omega(h)$ commutes with every $\rho_y$, so is a
  scalar (Schur). Its value on the vacuum is $\Delta(h)\,(\omega((gh)^{-1})\omega(g)e)(0)$, a double
  integral; the substitutions $y=(gh)s$, $b=hx$, Fubini and $s=x+t$ turn it into the cocycle
  integral $\iint e(hx)e(ghy)\beta(x,y)e(x+y)$. Fubini needs $\sigma$-finiteness, which follows
  from the vacuum: translates of $\{|e|>1/2\}$ cover $W$.
- **Unitarity.** $\langle u,\omega(g)w\rangle=\langle\omega(g^{-1})u,w\rangle$ by one substitution.
- **Trivial cocycle.** $\overline{\Delta(g)}\,(\omega(g)e)(0)=1$ is the cocycle integral for
  $(g,g^{-1})$, computed directly.
- **Wiener bound.** On a neighbourhood $K$ of $0$, $|u(-\kappa s)|\ge|u(0)|/2$; hence each term
  $\|T\rho_{\kappa\varphi_i}v\|$ is at most an average over $\varphi_i+K$ of
  $F(s)=\int|v(z)|\,|g(tz+s)|\,dz$, and $\int F=\|g\|_1\|v\|_1$. Count overlaps.
- **Products.** $(v\otimes w)(x_1,x_2)=v(x_1)w(x_2)$ by applying the two reproducing identities in
  turn; inner products and norms factor by Fubini.
- **Coordinates.** $v\mapsto\sigma\circ v\circ\varphi$ is an isometry; $\sigma$ (identity or
  conjugation) is used only as a real-linear isometry, so there is no case split.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| operator defined by the integrated action | same, plus its explicit kernel formula |
| scalar found by rearranging iterated integrated actions | Schur, then two changes of variable and Fubini |
| Wiener bound with an auxiliary integer multiplier | averaging with constant $1/(\delta\,\mu(K))$ |
| identities for $\Delta$ via unitarity | direct cocycle integral |

No sorries. Statements are unchanged.

## Sources
- A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964) (from memory).
- G. Lion, M. Vergne, *The Weil representation, Maslov index and theta series*, 1980 (from memory).
- S. Kudla, *Notes on the local theta correspondence* (from memory).
