# Cohomology of rules of points by explicit cochains

## Original goal

A "space" is a rule $Y$ giving a set of points $Y(A)$ for every test ring $A$ (for a system of equations: its solutions in $A$), with a map $Y(f)$ for every ring map $f$. Coefficients are a rule $F$ of abelian groups. The original file defines $H^n(Y,F)=\mathrm{Ext}^n(\mathbb Z[Y],F)$, fixes the class of test rings, proves formal rules (pull-back, push-forward, induction on the degree) and sets the vocabulary for fixed-point formulas and Frobenius congruences. About 480 later files rest on it.

## What the rewrite does

**Cochains.** For a source $N$ and coefficients $F$, an $n$-cochain assigns to each string $s=(A_0\xrightarrow{f_1}\cdots\xrightarrow{f_n}A_n)$ an additive map $c(s):N(A_0)\to F(A_n)$. For $N=\mathbb Z[Y]$ this is a function $c(y;f_1,\dots,f_n)\in F(A_n)$ of a point $y\in Y(A_0)$, and
$$(dc)(y;f_1,\dots,f_{n+1})=c(f_1y;f_2,\dots)+\sum_{i=1}^{n}(-1)^ic(y;\dots,f_{i+1}f_i,\dots)+(-1)^{n+1}f_{n+1}c(y;f_1,\dots,f_n).$$
All faces are one formula (`reindex` along a monotone map of indices), so $d\circ d=0$ follows from the cosimplicial identities.

**General $N$.** Additive cochains give $\mathrm{Ext}$ only when every $N(A)$ is free. In general take the two-step presentation $0\to K_N(A)\to\bar{\mathbb Z}[N(A)]\to N(A)\to0$, where $\bar{\mathbb Z}[M]$ is the free group on $M$ with $[0]=0$. A cochain is a pair $(c,e)$ with $c$ on $\bar{\mathbb Z}[N]$ and $e$ one degree lower on $K_N$, and $d(c,e)=(dc,\;c|_{K}-de)$. Then $H^n(N,F)$ = cocycles / coboundaries. When $N(A)$ is free, $c\mapsto(c\circ\mathrm{ev},0)$ is a bijection on cohomology.

**Connecting maps.** For complexes exact in each degree, $\delta z$ is: lift $z$ to $b$, apply $d$, pull back to $a$. Well-definedness, additivity, naturality and injectivity in degree 0 are proved. This gives the long exact sequence in $F$. For $0\to M_1\to M_2\to M_3\to0$ in the source, the cochains of $M_3$ are compared with the kernel of restriction from $M_2$ to $M_1$, and $\delta$ of that kernel sequence is transported.

**Further.** Dimension shifting uses the coinduced rule $I(A)=\prod_{A\to B}\prod_{\chi\in F(B)^\wedge}\mathbb Q/\mathbb Z$, with $x\mapsto(\chi\mapsto\chi(F(f)x))$; $\mathbb Q/\mathbb Z$ is divisible, so these values are injective groups. (An earlier version used the double character group, which is not injective: for $F=\mathbb Z/2$ on one object it gives back $\mathbb Z/2$, and $\mathrm{Ext}^1(\mathbb Z/2,\mathbb Z/2)\neq0$.) The Yoneda product is defined by recursion on the second degree. Locally constant functions $\mathrm{Spec}\,A\to\Lambda$ are the elements $u=\sum e_\lambda[\lambda]$ of $A[\Lambda]$ with $\Delta u=u\otimes u$, $\varepsilon u=1$: orthogonal idempotents with sum 1. Comparisons (change of tests, map of coefficients, map of sources) compose.

**Laws of the product.** Write $x\cdot y$ for $x\in\mathrm{Ext}^p(N,F)$, $y\in\mathrm{Ext}^q(F,G)$. By induction on $q$ (a class of degree $q>0$ is $\delta y'$, and $x\cdot\delta y'=\delta(x\cdot y')$) one gets: units, additivity in both variables, $a^*(x\cdot y)=a^*x\cdot y$, $\gamma_*x\cdot y=x\cdot\gamma^*y$, $\beta_*(x\cdot y)=x\cdot\beta_*y$, associativity.

**Signs.** With $e\in\mathrm{Ext}^1(F_3,F_1)$ the class of a short exact sequence, $\delta x=x\cdot e$ (coefficients, no sign), while the connecting map in the source is $\partial x=(-1)^{n+1}e\cdot x$ for $x$ of degree $n$. The formula for $\partial$ is stated (sorry): at $n=0$, with a retraction $r:M_2\to M_1$, $d(f\circ r)=-f\circ d\sigma\circ\beta$ where $\sigma=$ the matching section; the induction uses that the two connecting maps of a $3\times3$ diagram anticommute. From it follow $\partial(x\cdot y)=(-1)^q\,\partial x\cdot y$, $\delta\partial=-\partial\delta$ and naturality of $\partial$.

**Exact functors.** An exact $\Phi$ (e.g. restriction of tests, or $M\otimes-$ for flat $M$) is additive (proved from exactness of $0\to M\to M\times M\to M\to0$) and acts on classes by $\Phi(\mathrm{mk}_0f)=\mathrm{mk}_0(\Phi f)$, $\Phi(\delta y)=\delta_{\Phi I}(\Phi y)$ where $y$ is a lift in the coinduced sequence. To see that this commutes with *every* connecting map: extend each character of $F_1$ along $F_1\subset F_2$, which maps $0\to F_1\to F_2\to F_3\to0$ to the coinduced sequence; two lifts differ by a class from the coinduced rule, which dies under $\delta$. Additivity, naturality in $N$, $F$ and $\Phi$, composition, identity, compatibility with the product, and agreement with the cochain restriction `H.restrict` follow by induction on the degree.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| $\mathrm{Ext}^n(N,F)$ | cocycles mod coboundaries of $(c,e)$ |
| injective resolutions, `extClass` | lift and apply $d$ |
| `Ext.mapExactFunctor` | dimension shifting (cochain formula for restriction) |
| `x.comp y h` | `H.yoneda x y h` |
| projective $\mathbb Z[h_A]$ | prepending homotopy (stated) |
| `LocallyConstant (Spec A) Λ` | orthogonal idempotents in $A[\Lambda]$ |
| scheme over $R$ | rule of points over $\mathrm{Hom}(R,-)$ |
| tangent space, $\mathrm{End}\,T$ | $k^d$, a $d\times d$ matrix |
| Galois covering of schemes | torsor condition on field points; Galois coordinates |

**Open (sorries).** Three exactness chases for the long sequence; the comparisons `bijective_cochToRes` and `bijective_resToKer` and the transport of exactness; projectivity of the two free groups (that subgroups of free abelian groups are free); degree 0; vanishing for representables and coinduced rules; compatibility of the product with connecting maps; the sign formula for the source connecting map; anticommutation for natural rows (`delta_delta_anticomm`); prism identity for `pull_whiskerRight`; idempotent identities for step functions; additivity of pull-back in the source and a few linearity goals.

## Sources

Search results seen only as summaries (not opened): universal δ-functors, Stacks Project tag 010P, https://stacks.math.columbia.edu/tag/010P ; anticommuting connecting maps of an exact 3×3 square, A. Martsinkovsky, J. Russell, arXiv 1701.00268, https://arxiv.org/pdf/1701.00268 . The sign $(-1)^{n+1}$ was derived by hand for this cochain model, not taken from a source.

Cited from memory, not re-read (the bibliographic data of Baues–Wirsching and the content of tag 00EC were confirmed by a search, https://doi.org/10.1016/0022-4049(85)90008-8 ): C. Weibel, *An Introduction to Homological Algebra*, ch. 1 (long exact sequences, cones) and ch. 8 (bar and cotriple resolutions); H.-J. Baues, G. Wirsching, *Cohomology of small categories*, J. Pure Appl. Algebra 38 (1985) (cochains on strings of maps); idempotents and clopen subsets of the spectrum (Stacks Project, tag 00EC, https://stacks.math.columbia.edu/tag/00EC).
