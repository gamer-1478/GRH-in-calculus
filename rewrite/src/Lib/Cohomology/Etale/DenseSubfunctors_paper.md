# Dense subfunctors and splitting by idempotents

## Original goal

Cut a space into pieces: a part $U\subseteq Y$ (closed under all test maps) is *dense* if over every point of $Y$ it carries the same cohomology. The file gives a calculus of dense parts, shows that splitting a test ring by an idempotent gives a dense cover, and deduces Zariski descent.

## What the rewrite does

* Mayer–Vietoris: $0\to\mathbb Z[U\cap V]\xrightarrow{x\mapsto(x,-x)}\mathbb Z[U]\oplus\mathbb Z[V]\xrightarrow{a+b}\mathbb Z[U\cup V]\to0$, objectwise.
* Dense parts are stable under preimage, enlargement and intersection, and are transitive.
* For finitely many maps $f_i$ and integers $c_i$: on the locus where $\sum c_i[f_ix]=0$ the pull-backs cancel, so if the locus carries all cohomology then $\sum c_if_i^*=0$ (proved).
* For an idempotent $e$, $A\cong A/e\times A/(1-e)$ (proved). Outside a maximal ideal, a given $g$ divides the image of an idempotent outside it (proved from $bg+d=1$).
* If idempotents cut test objects, a ring with $0=1$ under every point forces $H^n=0$ (proved by showing the zero map of coefficients acts bijectively).
* In a reduced ring $(e)$ is radical, so $A/(e)$ is again a test ring (proved).

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| Ext of $\mathbb Z[Y]$ | cochains on points (`Basic`) |
| biproduct, short complex | pairs `prodAb` (now in `Basic`), `IsShortExact` |
| locally constant functions | `StepFn`, idempotents in $A[\Lambda]$ |
| projectives for the two pieces | represented rules $h_{A/e}$, $h_{A/(1-e)}$ |

**Open (sorries).** Naturality of the two Mayer–Vietoris maps and their exactness; density implies equivalence; transitivity; finite unions; the partition theorem and Zariski descent; two quotient-map identities and the product decomposition of step functions.

## Sources

Cited from memory: Stacks Project, idempotents and products (tag 00EC, https://stacks.math.columbia.edu/tag/00EC) and Mayer–Vietoris for sheaf cohomology.
