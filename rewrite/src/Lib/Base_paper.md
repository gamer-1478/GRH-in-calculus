# Moving a matrix across the dot product

**Original goal.** One identity used throughout the proof: for complex vectors with
$\langle u,v\rangle=\sum_i \overline{u_i}\,v_i$ and a matrix $B$ with conjugate transpose $B^*$,
$$\langle Bx,y\rangle=\langle x,B^*y\rangle .$$
Gram determinants, lattices with hermitian forms and theta series all rely on it.

**What the rewrite does.** It proves the same statement by coordinates. Both sides expand to a double sum,
$$\sum_i\sum_j \overline{x_j}\,\overline{B_{ij}}\,y_i ,$$
taken in the two possible orders, and finite sums can be exchanged. The entries may lie in any ring with a
conjugation; the order of the factors is kept, so no commutativity is needed.

| Original | Rewrite |
|---|---|
| Library lemmas on vector–matrix products | Exchange of two finite sums |

No open steps. **Sources:** none; this is standard linear algebra.
