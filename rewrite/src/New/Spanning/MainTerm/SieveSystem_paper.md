# Sieve systems: chains of kernels

## Original goal

A *sieve system* is a chain of kernels $J_0,\dots,J_{n+1}$ on pairs of sequences $p,q$ ("heads"). For
$i\le n$, writing $p[i\mapsto c]$ for $p$ with its $i$-th entry replaced,
$$J_i(p,q)=\int J_{i+1}(p[i\mapsto u(c)],q[i\mapsto u(c)])\,dc,\qquad
\Big|\int\psi(\xi c)\,J_{i+1}(\dots)\,dc\Big|\le\beta(\xi)\,\Lambda_i(p)\Lambda_i(q)\quad(\xi \text{ a unit}).$$
The top kernel $J_{n+1}$ is continuous and positive semidefinite on heads with a common $n$-th entry,
$|J_0|\le E_n$, and $|J_{i+1}(p,q)|\le\beta\,\Lambda\Lambda$ when $\iota p_i-\iota q_i$ is a unit.
The global sieve of the GRH proof applies this to one product of such systems over the places. The file
shows that products are again systems, and that the sum $\sum_{p,q}J_{i+1}(p,q)$ over a finite family
is integrable, recursive, Fourier-bounded, nonnegative and lower semicontinuous.

## What the rewrite does

The names, the axioms and the statements are those of the original. The weights are explicit:
$\ell_k(r)=r^k\min(1,r)^6$ (`dampedPower`) and `headWeight`, a product over the partial products
$\delta_l=p_0\cdots p_l$ of $\max(1,|\delta_l|^{-1})^K$, zero if some $|\delta_l|>R$.

1. **Entrywise products** (`posSemidef_mul_entrywise`). Let $S=\sqrt B$, hermitian, so that
   $B_{ij}=\sum_k\overline{S_{ki}}S_{kj}$. Then
   $\sum_{ij}\bar x_ix_jA_{ij}B_{ij}=\sum_k\sum_{ij}\overline{(S_{ki}x_i)}A_{ij}(S_{kj}x_j)\ge0$.
2. **Fubini** (`integrable_and_integral_prod_mul_snd`).
   $\int_{\mathbb C^\tau\times C}\prod_vg_v(z_v)\,h(c)=\prod_v\int g_v\cdot\int h$.
3. **Product systems** (`SieveSystem.pi`). The kernel, twist, weight and decay are products over the
   factors. The recursion and Fourier bound follow from step 2, positivity from step 1, the other
   bounds by multiplying the factor bounds.
4. **Sums over pairs.** Finite sums pass through the integral; with the triangle inequality the
   Fourier bound becomes $\beta(\xi)\big(\sum_p\Lambda_i(p)\big)^2$.
5. **Positivity.** Induction on $d=n-i$. For $d=0$ the sum is $\mathbf 1^*M\mathbf 1\ge0$ with $M$
   the Gram matrix of the top kernel. For $d>0$ it is the integral of the sum one floor up.
6. **Lower semicontinuity.** Induction on $d$. For $d=0$ the sum is continuous. For $d>0$ it equals
   $\int G(y,z)\,dz$ with $G\ge0$ lower semicontinuous in $y$. Take $y_m\to x$ along which
   $\int G(y_m,z)\,dz\le r$; Fatou gives $\int G(x,z)\,dz\le\int\liminf G(y_m,z)\,dz\le r$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| Schur product theorem quoted from the library (Hadamard product) | square-root Gram expansion |
| Fubini inside the product proof | separate lemma on $\mathbb C^\tau\times C$ |
| descending induction on $i$ | induction on the number $n-i$ of remaining integrals |
| Fatou along the neighbourhood filter | Fatou along sequences, stated as a general lemma |

No sorries. Nothing was compiled.

## Sources

- Schur product theorem, <https://en.wikipedia.org/wiki/Schur_product_theorem> (search result only).
- Fubini and Fatou: standard, from memory.
