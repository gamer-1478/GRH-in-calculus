# Chains of bilinear steps as multi-index arrays

## Original goal
The global argument applies $j$ successive theta lifts, each bilinear in (datum, form). The file
packages the data as an iterated tensor product so that the composite extends linearly from pure
data, and gives a few facts on finite $\mathrm{GL}_n$ and on separating linear forms.

## What the rewrite does
Choose a basis $(e_a)$ of each data space $S_i$. The data of $j$ steps is a finitely supported array
$c(a_0,\dots,a_{j-1})$.
1. A pure datum has $c(a)=\prod_i (f_i)_{a_i}$.
2. The chain map is the contraction $c\mapsto\sum_a c(a)\,b_{j-1}(e_{a_{j-1}})\cdots b_0(e_{a_0})x$.
3. The identity $\mathrm{lift}(s\otimes z)=b_j(s,\mathrm{lift}(z))$ is checked on basis elements.
4. A unit-entry vector is a matrix column: $1+(v-e_j)e_j^T$ has inverse $1-v_j^{-1}(v-e_j)e_j^T$.
5. Separating forms: write $Z=\sum_j c_j\otimes e_j$ with $e$ a basis of a finite lattice; every
   form kills each $c_j$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| iterated tensor product module | arrays `(Π i : Fin j, Idx i) →₀ ℂ` |
| `s ⊗ₜ z` | `TensorChain.tmul j s z` |
| `1 : ℂ` at length 0 | `TensorChain.scalar 1` |
| `TensorProduct.ext'` | `TensorChain.ext_tmul` |

Open steps: none (`sorry` count 0; not compiled).

## Sources
- T. Kolda, B. Bader, *Tensor decompositions and applications*, SIAM Review 2009 (arrays and outer
  products); cited from memory.
