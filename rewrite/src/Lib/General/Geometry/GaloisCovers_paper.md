# Embeddings into ℂ, generic points and Galois coverings

## Original goal
The file (a) matched any two embeddings of a countable ring into $\mathbb C$ or $\overline{\mathbb Q}_\ell$,
(b) showed that a fixed injective character $\overline{\mathbb F}_p^\times\to\mathbb C^\times$ exists,
(c) found "very general" complex points in holomorphic families, and (d) built closures of point sets
and proved properties of finite Galois coverings (étale, fibres are orbits, smoothness is inherited).
These let one move points between the complex, $p$-adic and algebraic sides.

## What the rewrite does
1. **Matching.** Choose transcendence bases of $\mathbb C$ and $L$ over the countable ring; they have
   the same size. Match them, then adjoin all roots. To extend $\varphi:D\to\mathbb C$ to a field $K$,
   send a transcendence basis of $K$ injectively into one of $\mathbb C$, then choose roots.
2. **Character.** For $M\mid N$ a primitive $M$-th root $\omega$ equals $\zeta^{N/M}$ with $\zeta$
   primitive of order $N$, since units mod $N$ surject onto units mod $M$. Extending along the cyclic
   subgroups gives the embedding (limit step open).
3. **Generic points.** For analytic $\varphi:U\to\mathbb C^n$, $U$ connected, and countable ground ring,
   each polynomial not vanishing identically on $\varphi(U)$ vanishes only on a nowhere dense set
   (identity theorem). Baire gives $b$ avoiding all of them.
4. **Closure** of a point set $D$: common zeros of all polynomials vanishing on $D$.
5. **Galois coverings.** $G$ acts on a ring $B$. If $(b-gb)$ generate $1$ for each $g\ne1$, the product
   $\prod_{g\ne1}\sum_j a_{gj}(h\,b_{gj}-g\,b_{gj})$ is $\delta_{h,1}$ and has the form
   $\sum_i x_i\,h(y_i)$. Then
   * $b=\sum_i x_i\,\mathrm{tr}(y_ib)$;
   * $(g\mapsto\sum u_j\,g v_j)$ takes every value on $G$ (the covering splits over itself);
   * two field points $\varphi,\psi$ equal on traces satisfy $\psi=\sum_g c_g\,\varphi\circ g$, so by
     independence of characters $\psi=\varphi\circ g$;
   * distinct $g$ give distinct points, so each fibre has $|G|$ elements.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| Steinitz's theorem relative to $K$ | matching transcendentals, then roots |
| Teichmüller lifts and Witt vectors | tower of roots of unity |
| scheme-valued holomorphic family, specialisation | analytic $\mathbb C^n$-valued map, vanishing of polynomials |
| reduced closed subscheme of a product | common zeros |
| Galois covering of schemes | group action on functions with Galois coordinates |
| fibres via quotient schemes | linear independence of characters |

Open step (1 sorry): assembling the injective character from the root-lifting lemma.
The statements on smoothness of a base change and on integral closure are not restated.

## Sources
- S. Chase, D. Harrison, A. Rosenberg, *Galois theory and Galois cohomology of commutative rings*,
  Mem. AMS 52 (1965) (from memory); S. Chase, A. Rosenberg, Nagoya Math. J. 27 (1966),
  <https://resolve.cambridge.org/core/journals/nagoya-mathematical-journal/article/theorem-of-harrison-kummer-theory-and-galois-algebras/DBD7F5B429633080AF65301691508D63>
  (search result only).
- E. Artin, *Galois Theory* (independence of characters; from memory).
