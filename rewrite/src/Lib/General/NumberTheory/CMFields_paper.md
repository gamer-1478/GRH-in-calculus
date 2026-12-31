# Recognising CM fields

## Original goal
A CM field is a number field with no real embedding on which complex conjugation acts by one and the
same operation in all embeddings. The file showed two ways to recognise one, in particular
$L=E[X]/(P)$ when all complex roots of $P$ have the same rational $|r|^2=\nu$, and described the
finite adeles of $L$ as polynomials over those of $E$ modulo $P$. This is used to build the fields
needed for base change.

## What the rewrite does
* If every $x$ has $y$ with $\varphi(y)=\overline{\varphi(x)}$, then $x$ solves
  $t^2-(x+y)t+xy=0$ with real coefficients. A primitive element shows $[L:L^+]\le 2$, and it is not
  $1$ because $L$ has no real embedding.
* For $E[X]/(P)$, conjugates are found on generators: constants go to $\bar a$, the root to
  $\nu/\text{root}$; sums and products follow.
* Adeles are handled in coordinates on $1,\theta,\dots,\theta^{n-1}$: surjectivity reads off
  coordinates; the kernel follows from division with remainder and linear independence;
  compatibility with conjugation is checked on constants and on $X$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| injectivity and counting of places over $L^+$ | real quadratic equation |
| sum over coefficients of a polynomial in the root | closure under $+$, $\cdot$ from generators |
| minimal polynomial over the adele ring | remainder and coordinates |

No sorries.

## Sources
* The characterisation of CM fields by a conjugation commuting with all embeddings is standard
  (L. Washington, *Introduction to Cyclotomic Fields*; from memory, not opened).
* Wikipedia, *CM-field*, https://en.wikipedia.org/wiki/CM-field (located by web search).
