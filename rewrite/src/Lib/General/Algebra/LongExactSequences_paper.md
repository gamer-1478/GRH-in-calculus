# Long exact sequences

## Original goal
Cohomology of a short exact sequence gives $0\to A^0\to B^0\to C^0\to A^1\to\cdots$. The file proves four/five lemmas for maps of such sequences, so that comparisons of cohomology can be proved by dévissage.

## What the rewrite does
* A long exact sequence is a list of abelian groups and maps with $\ker=\mathrm{im}$; a ladder is three families of maps with commuting squares.
* The preimage and vanishing lemmas are direct element chases.
* Cohomology is $\ker d_n/\mathrm{im}\,d_{n-1}$ for matrices with $d^2=0$; a short exact sequence of complexes is $\begin{pmatrix}d_A&h\\0&d_C\end{pmatrix}$, with connecting map $c\mapsto hc$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Ext groups in sheaf categories | kernels/images of matrices |
| `Ab` objects | abelian groups |

Open: family version, four lemma, one direction of the five lemma, the snake lemma for block matrices.

## Sources
Standard homological algebra; [Stacks, tag 010V](https://stacks.math.columbia.edu/tag/010V).
