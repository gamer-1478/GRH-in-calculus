# A zero-free region

## Original goal
For large $l$: $L(s,\chi)$ (pole removed) has no zero in $\operatorname{Re}s\ge1-l^{-25}$, $|s|\le e^l$, and its logarithmic derivative there is at most $2l^{25}$. This gives the decay in the prime number theorem.

## What the rewrite does
1. **A monotone function.** For real $\sigma>1$ put
$h(\sigma)=3\log|L(\sigma,1)|^2+4\log|L(\sigma+it,\chi)|^2+\log|L(\sigma+2it,\chi^2)|^2.$
Then $h'(\sigma)=-2\sum_{(n,N)=1}\Lambda(n)n^{-\sigma}\,(3+4\cos\theta_n+\cos2\theta_n)$, where $e^{i\theta_n}=\chi(n)n^{-it}$. Each bracket is $2(1+\cos\theta_n)^2\ge0$, so $h$ decreases. Since $h(\sigma)\to0$, $h\ge0$, i.e. $|L_1|^3|L_\chi|^4|L_{\chi^2}|\ge1$.
2. With the bounds of the previous file, $\eta^3\le256\,l^7|\mathsf f(s)|^4$ for $\operatorname{Re}s\ge1+\eta$; with $\eta=l^{-25}$, $|\mathsf f(s)|\ge12\,l^{-22}$. Near $s=1$ with $\chi^2=1$ a lower bound at $1$ is assumed (it holds by continuity for fixed $\chi$).
3. **Crossing the line.** Integrate $|\mathsf f'|\le 2l^3$ along the horizontal segment from $s$ to $s+2\eta$: the value changes by at most $4l^{-22}$, so $|\mathsf f(s)|\ge 8l^{-22}$ and $|\mathsf f'/\mathsf f|\le l^{25}$.
4. Passing from $\mathsf f$ to the entire function adds $1/s$ in the principal case.

## Original vs. rewrite

| original | rewrite |
|---|---|
| library 3-4-1 inequality for Euler products | derivative of $h$, termwise square, limit at $\infty$ |
| convex mean-value inequality on a disc | one-variable estimate on a segment |

No `sorry`. Not compiled. All exported names and statements are unchanged.

## Sources
- H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I*, 2007, ch. 6 and 11 (from memory).
- N. Elkies, Math 229 notes on the classical zero-free region, https://people.math.harvard.edu/~elkies/M229.22/free.pdf (search result only).
