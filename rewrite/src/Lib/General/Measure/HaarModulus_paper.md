# The factor $|\det g|$ and indices of lattices

## Original goal
To compute how a linear map scales Haar measure on $R^n$ (the modulus), to identify it with indices of lattices $\#(\mathbb O^n/g\,\mathbb O^n)$, and to compare measures under a homomorphism of groups.

## What the rewrite does
- **Counting cosets**: for $K$ compact and $H$ open, $\mathrm{vol}K=[K:H\cap K]\cdot\mathrm{vol}(H\cap K)$. Comparing $L$ and $gL$ with $gL\cap L$ gives $|g|^{-1}=[L:gL\cap L]/[gL:gL\cap L]$.
- **Residues**: for $a\in O$ invertible, $|a|^{-1}=\#(O/aO)$ (`genIndex_eq_card`).
- **Integral invertible matrices** preserve $O^n$, so have modulus $1$.
- **Diagonal matrices**: the product measure is pushed forward coordinate by coordinate, so the factors multiply.
- **General $g$**: Smith normal form $g=k\,\mathrm{diag}(d)\,k'$ gives $|g|=|\det g|$.
- **Push-forward** of $\mu|_O$ along $\pi:Z\to G$: compute $\int\!\int f(y^{-1})1_K(zy)\,d\eta(y)\,d\pi_*\mu(z)$ in two orders, using two translations, to get $\eta(K)\,\pi_*\mu|_O=\mu(\pi^{-1}K\cap O)\,\eta^{-1}$.
- $1\le|u|^{-1}$ for $u\in R$ from $uR\subseteq R$; $\det$ and cofactors of integral matrices are integral by the Leibniz formula.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| module character of $\mathrm{GL}_n$ | change-of-variables factor, computed by coset counts |
| Mathlib convolution identity of two invariant measures | Tonelli written out |
| adjugate via ring-map functoriality | cofactors as determinants of integral matrices |

No open steps. All names and strengths are kept (general locally compact rings). `measure_eq_relIndex_mul` is new. The file depends on `Lib/General/LinearAlgebra/IntegralLattices`.

## Sources
- Haar measure and $|\det g|_p$ on $\mathbb Q_p^n$: [arXiv:2306.07110](https://arxiv.org/pdf/2306.07110) (search result only).
- A. Weil, *Basic Number Theory*, Ch. I (module of an automorphism; from memory).
