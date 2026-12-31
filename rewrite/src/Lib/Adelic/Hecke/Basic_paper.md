# Hecke operators as sums over cosets

## Original goal
Set up, for a group $G$ with a representation $\pi$ on $W$: the vectors on which a subgroup $K$ acts
by a character (level space), the Hecke operators $T_f=\sum_{g\in G/K} f(g)\pi(g)$, the weighted class
sums $\sum_{c\in\Gamma\backslash G/K} f(g_c)/\#(\Gamma\cap g_cKg_c^{-1})$, and the volume identity
$[K:H\cap K]\,\mu(H\cap K)=\mu(K)$. All Hecke eigenvalue arguments in the proof of GRH rest on these.

## What the rewrite does
The single tool is the **coset integral** $I_K(\varphi)=\sum_{q\in G/K}\varphi(q)$, the integral over
$G$ with $\mathrm{vol}(K)=1$. Three facts are proved for right $K$-invariant $\varphi$:

1. $I_K(\varphi)$ can be computed with any representatives (`cosetIntegral_eq_sum`);
2. substitution $g\mapsto xg$ leaves it unchanged (`cosetIntegral_translate`);
3. substitution along a surjection $a:G'\to G$ with $a^{-1}K=J$ (`cosetIntegral_comp`).

On a $K$-fixed $v$, $T_fv=I_K(g\mapsto f(g)\pi(g)v)$. Then:

* the translate $f(x^{-1}\cdot)$ has operator $\pi(x)T_f$ (substitute $g=xy$);
* composition: $T_{f'}T_f v=T_{f'*f}v$, by exchanging two finite sums and using the previous line;
* eigencharacter: if $\chi(k)f(kg)=f(g)$ then $\pi(k)T_fv=\chi(k)T_fv$.

A level space is the common eigenspace of the matrices $\pi(k)$. For the volume identity, $K$ is cut
into the disjoint translates of $H\cap K$, one per coset, all of the same measure.

## Original vs. rewrite

| original | rewrite |
|---|---|
| operator identities proved by rewriting finsums of endomorphisms | three substitution rules for the coset integral, applied to vectors |
| volume identity through the pulled-back measure on $K$ and an index lemma | explicit disjoint union of translates |
| class sum, level space, `heckeFun` | same definitions (they are already finite sums and eigenspaces) |

The definitions are kept because they are already the concrete objects and later files unfold them.
New names: `cosetIntegral` and its three rules, `apply_out_mk`, `smul_apply_mul_right`,
`finite_support_smul`, `heckeFun_apply`. No sorries.

## Sources
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions* (1971), ch. 3
  (cited from memory).
* B. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999) (cited from memory).
* M. Greenberg, J. Voight, *Lattice methods for algebraic modular forms on classical groups*,
  <https://arxiv.org/pdf/1209.2460> (seen as a search result only).
