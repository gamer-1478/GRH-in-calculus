# PrimeError: a prime-counting staircase and the poles of its transform

## Original goal

Fix a prime $d$ and $q\ge1$. Put $\lambda(n)=\Lambda(n)(1-(n/d))$ for $n\equiv1 \pmod q$ and $0$ otherwise ($\Lambda(n)=\log p$ for $n=p^k$; $(n/d)$ is the Legendre symbol), and
$$R_q(x)=\sum_{n\le x}\lambda(n)\Big(\tfrac1n-\tfrac1x\Big)-\frac{\log x}{\varphi(q)}-\operatorname{Re}G_q(1),\qquad G_q=\frac{\sum_\psi\big(E_{\psi\chi}'/E_{\psi\chi}-E_\psi'/E_\psi\big)-1}{\varphi(q)} .$$
Here $E_\psi$ is $L(s,\psi)$ with its pole removed and $\psi\chi(n)=\psi(n)(n/d)$. The goal: $\int_0^\infty R_q(e^v)e^{(1-s)v}dv$ continues to a function with at most simple poles in $\operatorname{Re}s>0$, at zeros of the $L$-functions. This is how zeros become visible to the error term.

## What the rewrite does

Same theorem (for $d\equiv7\pmod 8$, $(q,d)=1$), with the residue $\sum_\psi(\operatorname{ord}_\rho E_\psi-\operatorname{ord}_\rho E_{\psi\chi})/(\varphi(q)\rho(1-\rho))$.

1. **Elementary bounds.** $0\le\lambda\le2\Lambda$. A Mertens bound $\sum_{n\le N}\Lambda(n)/n\le2\log N$ comes from counting weighted lattice points under $dk\le N$: $\log N!=\sum_{d\le N}\Lambda(d)\lfloor N/d\rfloor$, proved by induction on $N$. The two partial sums are $\sum_{n\le y}\frac{\lambda(n)}n(n/y)^r$ with factors in a box, so are at most $2y$.
2. **Laplace–Stieltjes.** $S_r(e^v)$ is a staircase with a jump at each $v=\log n$. Writing it as a sum of indicators $v>\log n$ and exchanging sum with integral,
$$\int_0^\infty S_r(e^v)e^{(1-s)v}dv=\sum_n\lambda(n)n^{r-1}\int_{\log n}^\infty e^{-(s+r-1)v}dv=\frac{\sum_n\lambda(n)n^{-s}}{s+r-1}.$$
3. **Rotation average.** If $n\not\equiv1$, multiplying all characters by one with $\chi(n)\ne1$ permutes them, so $\sum_\psi\psi(n)=0$. Hence $\sum\lambda(n)n^{-s}=\frac{s}{\varphi(q)(s-1)}+G_q(s)$.
4. **Transform.** Two staircase integrals give $L/(s-1)-L/s$; subtracting the moments of $1$ and $v$ leaves $(G_q(s)/s-\operatorname{Re}G_q(1))/(s-1)$.
5. **$G_q(1)$ is real.** For real $x>1$, $G_q(x)$ is a real series minus a real number. Let $x\to1^+$ and use continuity.
6. **Residues.** From $f=(z-\rho)^mg$, $g(\rho)\ne0$: $(z-\rho)f'/f=(mg+(z-\rho)g')/g\to m$. At $s=1$ the transform is a difference quotient of a differentiable function, so $(s-1)\cdot$it $\to0$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| Partial summation via a library $L$-series lemma | Staircase as a sum of indicators, sum–integral exchange |
| Orthogonality via a residue-class function | Rotation of the character sum |
| Analytic continuation to show $G_q(1)$ real | Limit of real values from the right |
| Library `logDeriv` residue lemma | Direct factorisation argument |

No `sorry`. $L$-function facts (analyticity, finite order, non-vanishing on $\operatorname{Re}s\ge1$) and `IsPolar` come from `Lib.Analytic.EntireLFunction`. Nothing was compiled.

## Sources

- H. Davenport, *Multiplicative Number Theory*, cited by the original; from memory, not opened.
- H. Montgomery, R. Vaughan, *Multiplicative Number Theory I*, 2007, §1.3 (Laplace–Stieltjes form of Dirichlet series) and §4.2 (orthogonality); from memory, not opened.
- A. Strömbergsson, *Analytic Number Theory* lecture notes, https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf (seen in search results only).
