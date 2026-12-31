# Multiplicative functions of matrix representations

## Original goal
Prove that a multiplicative function $\varphi$ of finite Galois modules (on which a central element $z$ has no fixed vectors) is identically $1$ as soon as it is $1$ on the relatively projective ones. This controls Euler-characteristic type quantities.

## What the rewrite does
* A module is a matrix representation $\rho:G\to M_d(\mathbb Z/l)$ of a finite group (a continuous action on a finite module factors through one).
* A short exact sequence is a block triangular form $\begin{pmatrix}\rho_A&c\\0&\rho_D\end{pmatrix}$; $\det(\rho_B z-1)=\det(\rho_A z-1)\det(\rho_D z-1)$.
* Projective relative to $Q$: $\sum_{G/Q}\rho(x)T\rho(x)^{-1}=1$. If $l\nmid[G:Q]$, take $T=[G:Q]^{-1}$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| discrete module over a profinite group | matrices of a finite group over $\mathbb Z/l$ |
| short exact sequence | block triangular matrices |

Open: the main theorem and three block-entry identities.

## Sources
* D. G. Higman's criterion; J.-P. Serre, *Linear Representations of Finite Groups*, Part III (Cartan map).
