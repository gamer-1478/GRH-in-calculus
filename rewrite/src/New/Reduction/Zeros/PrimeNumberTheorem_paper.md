# PrimeNumberTheorem: the remainder tends to zero

## Original goal

For the remainder $R_q$ of `PrimeError`: $R_q(y)=\int_1^y\mathcal E(t)t^{-2}dt-c_q$ with $\mathcal E(t)=\sum_{n\le t}\lambda(n)-t/\varphi(q)$; it varies slowly; and $|R_q(y)|\le(\log y)^{-B}$ for every $B$ and large $y$. This is the prime number theorem in the class $1\pmod q$, needed to control error terms later.

## What the rewrite does

The same statements.

1. **Staircase height.** $0\le\sum_{n\le t}\lambda(n)\le12t$ (Chebyshev), so $|\mathcal E(t)|\le13t$. Monotone functions times $t^{-2}$ are integrable.
2. **Areas.** $\int_1^y\big(\sum_{n\le t}\lambda(n)\big)t^{-2}dt$ is split into one area per jump: the integrand of the $n$-th step vanishes on $[1,n)$, and on $[n,y]$ the area is $\lambda(n)(1/n-1/y)$ by the antiderivative $-1/t$. This gives the integral formula.
3. **Slow variation, without integrals.** For $y\le z$ each weight $(1/n-1/x)^+$ moves by between $0$ and $1/y-1/z$. The sum moves by at most $12(z-y)/y$ and $\log x/\varphi(q)$ by at most $(z-y)/y$, so $|R_q(z)-R_q(y)|\le13(z-y)/y$.
4. **Lipschitz in $v=\log y$.** Convexity gives $e^h\le1+2h$ on $[0,1]$, hence constant $26$.
5. **Size of $G_q(s)/s$.** Zero-free regions for finitely many $L$-functions give $|G_q(s)/s|\le l^{26}$ on $\operatorname{Re}s\ge1-l^{-26}$, $|s|\le e^l$.
6. **Tauberian theorem** (library) applied to $v\mapsto R_q(e^v)$ gives decay $v^{-B}$; squeezing gives $R_q\to0$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| Abel summation (library) | Sum of step areas, proved directly |
| Slow variation from $\int\mathcal E t^{-2}$ | Lipschitz bound for positive parts |
| $\lvert e^x-1\rvert$ estimate | Convexity of $\exp$ |

No `sorry`. The former gap `integral_count_div_sq` is closed, following the uncompiled draft `codex/X2/integral_count_div_sq.lean` in its idea (indicators, finite exchange, FTC). Imported: Chebyshev's bound, the zero-free region, the Tauberian theorem. Nothing was compiled.

## Sources

- Montgomery and Vaughan, *Multiplicative Number Theory I*, 2007, Ch. 11, Cor. 11.19 (Siegel–Walfisz); cited from memory, not opened.
- K. Kedlaya, *Notes on analytic number theory*, Ch. 11, https://kskedlaya.org/ant/chapter-11.html (seen in search results only).
