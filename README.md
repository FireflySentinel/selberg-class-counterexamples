# Counterexamples to Selberg's orthogonality conjectures

[![Lean](https://github.com/FireflySentinel/selberg-orthogonality/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/selberg-orthogonality/actions/workflows/lean.yml)

Qiyuan (Alex) Gu

[Paper](paper/selberg.pdf) · [LaTeX source](paper/selberg.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25259392)

For two functions $F,G$ in the Selberg class with Dirichlet coefficients $a_F(n),a_G(n)$, write

$$
C_x(F,G)=\sum_{p\le x}\frac{a_F(p)\overline{a_G(p)}}{p}.
$$

Selberg conjectured that $C_x(P,P)=\log\log x+O(1)$ for every primitive function $P$ and that $C_x(P,Q)=O(1)$ for distinct primitive functions $P,Q$.

The paper disproves both assertions in every integer degree $d\ge 7$. At every prime the Euler factor is the reciprocal of a polynomial of degree $d$ with distinct roots on the unit circle.

**Theorem 1.3.** For each integer $k\ge 1$ there are two distinct primitive entire functions $G_+,G_-$ of degree $d$ with the same functional equation. Every Dirichlet coefficient has absolute value zero or one. At the $j$th prime, both coefficients have absolute value one exactly when $k$ divides $j$. Their prime sums satisfy

$$
C_x(G_\pm,G_\pm)=\frac{\log\log x}{k}+O_{d,k}(1),\qquad
C_x(G_+,G_-)=-\frac{\log\log x}{k}+O_{d,k}(1).
$$

For $k=1$, every prime coefficient has absolute value one, yet the mixed sum is $-\log\log x+O(1)$. For $k=2$, both diagonal sums have leading coefficient $1/2$ and the mixed sum has leading coefficient $-1/2$.

**Theorem 1.4.** For $m$ distinct primitive functions of degree $d$ with the stated Euler factors, the possible matrices $M$ in

$$
\bigl(C_x(F_j,F_\ell)\bigr)_{j,\ell=1}^m=M\log\log x+O(1)
$$

form the closed convex hull of the matrices $ww^*$ with $w\in\mathbb C^m$ and $|w_j|\le d$ for all $j$. In particular, every diagonal coefficient in $[0,d^2]$ occurs.

**Theorem 1.5.** For every integer $d\ge 23$ there are two self-dual, everywhere tempered representations of $\mathrm{GL}_d(\mathbb A_{\mathbb Q})$ with trivial central character, unramified at all finite primes. Neither agrees almost everywhere with an automorphic representation. For every primitive Dirichlet character $\chi$, the finite standard twists $F_{+,\chi}$ and $F_{-,\chi}$ are distinct primitive functions in the Selberg class and satisfy the standard functional equations. Their prime sums satisfy

$$
C_x(F_{\pm,\chi},F_{\pm,\chi})=\frac14\log\log x+O_\chi(1),\qquad
C_x(F_{+,\chi},F_{-,\chi})=-\frac14\log\log x+O_\chi(1).
$$

**Corollary 2.2.** There are two distinct primitive entire functions $F,G$ of degree $d$ with the same functional equation for which both diagonal sums are $\log\log x+O(1)$, yet the line $\operatorname{Re}s=1$ is a natural boundary for meromorphic continuation of their formal Rankin–Selberg convolution $L(s,F\times\overline G)$.

**Corollaries 8.3 and 8.4.** Within the twists of one self-dual representation, all diagonal coefficients can be one while a mixed coefficient is $1/2$. In a separate example, all unitary twists satisfy the usual prime orthogonality relations, yet every pairwise formal Rankin–Selberg convolution with the dual has a natural boundary on $\operatorname{Re}s=1$.

**Theorem 14.1.** In every integer degree $d\ge 25$ a further construction gives nonautomorphic examples whose Dirichlet twists satisfy the standard functional equations and converge absolutely on $\operatorname{Re}s\ge 3/5$.

## Lean formalization

The Lean 4 formalization in [`lean/`](lean/) disproves both conjectures using the construction in version 2 of the paper. The theorem numbers in the Lean files refer to that version.

To build the formalization, run

```
cd lean
lake exe mathlib/cache get && ./fetch-grh-cache.sh && lake build
```

The primes in short intervals are counted with the Riemann hypothesis, from the `grh-compact` edition of [lsernau/grh-lean](https://github.com/lsernau/grh-lean). `fetch-grh-cache.sh` downloads its compiled files for Linux x86_64. Without this step `lake build` compiles that package from source.

[`lean/SelbergChallenge.lean`](lean/SelbergChallenge.lean) states the formalized results over Mathlib alone.
