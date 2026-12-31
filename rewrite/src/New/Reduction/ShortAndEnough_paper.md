# ShortAndEnough: short vectors, small index, and enough of them

## Original goal

There is a finite group of translates $s$ and maps $s\mathfrak p$ from a "source" space of forms to a "target" space. **Theorem A:** (a) the source is spanned by integral forms whose images all have lifts of length² at most $e^{\text{main}-m\cdot\text{rem}+fa\log^4b}$; (b) families of such images have logarithmic index at most $\#t\cdot\dim\text{src}\cdot 2fa\log^3b$. **Theorem B:** images of few translates span at least $(1-4/b^2)$ of the target. These feed the main inequality (a determinant cannot be both small and large).

## What the rewrite does

The same theorems. Forms are coordinate vectors in $\mathbb C^n$ and $s\mathfrak p$ is a $d_T\times\dim$ src matrix.

**The gain factor.** $c_B=\prod_l l^{-g_l}$ with $g_l=\lfloor\text{gain}_l-\text{err}_l\rfloor$, a positive rational. Induction over the prime product gives $v_l(c_B)=-g_l$; other primes are $l$-adic units, so $|c_B|_l=|l|_l^{-g_l}$; and $\log c_B=\sum(-g_l)\log l$. The level $N\ge x_1$ is not among the small primes, so the sums split.

**A(a).** $\Theta_1s\mathfrak p\varphi$ is $c_B$ times a coordinate vector $u$. A rational scalar is fixed by every field automorphism $\sigma$, so $(\sigma c_Bu)^*G(\sigma c_Bu)=c_B^2(\sigma u)^*G(\sigma u)$. The bound for $u$ (imported) plus $2\log c_B$ fits the budget: the gains cancel.

**A(b).** Lift a family of images to the source. A matrix $m$ over the $l$-adic integers with $\det m\mid l^{\,j}$ moves the lifts into a module $S$ where the chain is divisible enough; by linearity the same row operations work on the images, since $c_B\cdot(\text{chain})$ is then integral.

**B.** A second-moment (spreading) theorem gives $t$ with $\#t\cdot D_X\le5d_T\log(1+2b^2)$ whose images of all forms span $(1-2/b^2)d_T$. Restricting to ramified forms loses at most $\#t(D_X-\dim\text{src})\le 2d_T/b^2$. The dimension of the span is the rank of the block row $[s\mathfrak p]_{s\in t}$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| Norms of class sums | Squared length of coordinate vectors, $c^2$ scaling |
| Gain factor through norms | $p$-adic valuations of a rational number |
| Transport of colength along a map | Explicit row operations on the family |
| Ranges of linear maps | Column spaces; rank of a stacked matrix |

No `sorry`. The three valuation lemmas and `norm_invGainFactor` follow the uncompiled drafts in `codex/X4/`; the block-row rank lemma follows `codex/X1/StackedRange.lean`. Imported: the seesaw identity, the divisibility and size theorems for the chain of lifts, the spreading theorem. Nothing was compiled.

## Sources

- L. Welch, *Lower bounds on the maximum cross correlation of signals*, 1974 (rank from second moments); from memory, not opened.
- M. Haikin, R. Zamir, D. Gavish, *Frame moments and Welch bound with erasures*, https://arxiv.org/pdf/1801.04548 (search result).
- L. Wolsey, greedy submodular covering, 1982; cited by the imported module, from memory.
- F. Gouvêa, *p-adic Numbers* (valuations, $|q|_p=p^{-v_p(q)}$); from memory, not opened.
