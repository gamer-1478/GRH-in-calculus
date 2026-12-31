# Finite adeles of number fields

## Original goal

`Lib/Adelic/Adeles/Basic.lean` sets up, for a number field $E$: the ring of finite adeles
$\mathbb{A}_{E,f}$, its integral subring $\hat{\mathcal{O}}=\prod_w \mathcal{O}_w$, the completions
$E_w$ and their topology, density of $E$, functoriality under embeddings, complex conjugation for
CM fields, idempotents of sets of places, base change along $L/K$ and Galois descent.

## What the rewrite does

**Model and why the types are kept.** A finite adele already is a coordinate vector
$(x_w)_w$, $x_w\in E_w$, with $x_w$ integral for all but finitely many $w$ (Mathlib's restricted
product). About 680 later files use `HeightOneSpectrum`, `adicCompletion` and `FiniteAdeleRing`
with their Mathlib instances and lemmas, so these types are kept. A home-made model would have to
rebuild that whole interface. Definitions are unchanged; the arguments are made concrete.

**Congruence basis.** For every neighbourhood $U$ of $0$ there is $N\neq0$ with
$N\hat{\mathcal{O}}\subseteq U$: a basic neighbourhood restricts finitely many coordinates to balls
$v_w\le e^{-n_w}$, and $N=\prod q_w^{n_w}$ works because $v_w(q_w)\le e^{-1}$. Conversely
$N\hat{\mathcal{O}}$ is open since $N$ is a unit. Compactness arguments, denominators, countability
of the neighbourhood filter (hence Polishness) and density all come from this one statement.

**Valuations under an embedding.** For $w\mid u$ one needs $e\neq 0$ with
$v_w(f x)=v_u(x)^e$. Integers of $K_u$ stay integral (approximate by global integers and use
continuity), so units stay units; writing $x=\text{unit}\cdot p^{-k}$ with $p$ a global
uniformiser gives the formula, with $e=$ the order of $p$ at $w$.

**Strong approximation.** Density of $\mathcal{O}_E$ in $\hat{\mathcal{O}}$ is the Chinese remainder
theorem plus approximation at finitely many places. Density of $E$ follows by multiplying by $N$
and dividing again.

**Complex conjugation and roots of unity.** Involutivity on adeles is functoriality
($c\circ c=\mathrm{id}$). Roots of unity satisfy $\bar y y=1$ because they lie on the unit circle.
The element with $\omega+\bar\omega=1$, $\omega\bar\omega=2$ is minus the Gauss period
$\eta+\eta^2+\eta^4$ of a 7th root of unity.

**Base change.** $(a_i)\mapsto\sum a_i b_i$ is a change of coordinates. With the trace dual basis
$b_i^\ast$, $a_i=\mathrm{Tr}(x b_i^\ast)$, so there is one $N$ with $N a_i$ integral whenever
$x$ is integral (bounded inverse matrix). Hence the map is inducing; the image of a compact box of
coordinates is closed and contains $\mathcal{O}_L$, hence $\hat{\mathcal{O}}_L$; with
$\mathbb{A}_{L,f}=L+\hat{\mathcal{O}}_L$ this gives surjectivity.

**Descent.** $\sum_\sigma \sigma z$ comes from $K$ (expand $z$ in a basis; the coefficients are
traces). If $\sigma y=y$ for all $\sigma$, choose $c$ with $\mathrm{Tr}(c)=1$; then
$y=\sum_\sigma\sigma(yc)$.

## Original vs. rewrite

| Point | Original | Rewrite |
|---|---|---|
| Types and definitions | Mathlib | same |
| Neighbourhoods of 0 | via the map from the product of local rings | explicit $N=\prod q_w^{n_w}$ |
| Trace/descent | Galois invariance | averaging with a trace-one element |
| Base change surjectivity | own route | bounded coordinates, compact box, $L+\hat{\mathcal O}_L$ |

Open sorries: none. The file has not been compiled.

## Sources

- A. Sutherland, *18.785 Number Theory I*, lecture 25 (adeles, strong approximation, base change),
  <https://math.mit.edu/classes/18.785/2025/LectureNotes25.pdf> (seen as a search result only).
- Harvard course notes on adeles,
  <https://abel.math.harvard.edu/archive/129_spring_04/ant/html/node83.html> (search result only).
- J. W. S. Cassels, "Global fields", in Cassels and Frohlich, *Algebraic Number Theory*, ch. II
  sections 14-16; A. Weil, *Basic Number Theory*, ch. IV (both cited from memory).
