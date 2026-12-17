# The Riemann hypothesis, the orthogonality conjectures and the degree conjecture fail in the Selberg class

[![Lean](https://github.com/FireflySentinel/selberg-orthogonality/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/selberg-orthogonality/actions/workflows/lean.yml)

For two functions $F,G$ in the Selberg class with Dirichlet coefficients $a_F(n),a_G(n)$, write

$$
C_x(F,G)=\sum_{p\le x}\frac{a_F(p)\overline{a_G(p)}}{p}.
$$

Selberg conjectured that $C_x(P,P)=\log\log x+O(1)$ for every primitive function $P$ and that $C_x(P,Q)=O(1)$ for distinct primitive functions $P,Q$. The Riemann hypothesis for the Selberg class asserts that the zeros of every function in the class in the strip $0<\operatorname{Re}s<1$ lie on the line $\operatorname{Re}s=1/2$. The degree conjecture asserts that the degree of every function in the class is an integer.

**Theorem 1.3.** For every integer $d\ge 7$ and each integer $k\ge 1$ there are pairwise distinct primitive entire functions $G_\xi$ of degree $d$, indexed by the complex numbers $\xi$ of modulus one, with the same functional equation. At every prime the Euler factor is the reciprocal of a polynomial of degree $d$ with distinct roots on the unit circle. Every Dirichlet coefficient has absolute value zero or one, and at the $j$th prime the coefficient has absolute value one exactly when $k$ divides $j$. Their prime sums satisfy

$$
C_x(G_\xi,G_{\xi'})=\frac{\xi\overline{\xi'}}{k}\log\log x+O_{d,k}(1).
$$

For $k=1$, every prime coefficient has absolute value one, yet $C_x(G_1,G_{-1})=-\log\log x+O(1)$. For $k=2$, both diagonal sums have leading coefficient $1/2$ and the mixed sum has leading coefficient $-1/2$.

**Theorem 1.4.** For $m$ distinct primitive functions of degree $d\ge7$ with these Euler factors, the possible matrices $M$ in

$$
\bigl(C_x(F_j,F_\ell)\bigr)_{j,\ell=1}^m=M\log\log x+O(1)
$$

form the closed convex hull of the matrices $ww^*$ with $w\in\mathbb C^m$ and $|w_j|\le d$ for all $j$.

**Theorem 1.7 and Corollary 1.8.** For every integer $d\ge 23$ there are two self-dual, everywhere tempered representations of $\mathrm{GL}_d(\mathbb A_{\mathbb Q})$ with trivial central character, unramified at all finite primes, such that every twist of their standard $L$-functions by a character of $\mathbb Q^\times\backslash\mathbb A^\times$ is entire, bounded in vertical strips and satisfies the standard functional equation. Neither is nearly equivalent to an automorphic representation, so the character-twist conjecture of Piatetski-Shapiro fails for $\mathrm{GL}_d$ over $\mathbb Q$. For every primitive Dirichlet character $\chi$ the twists $F_{+,\chi}$ and $F_{-,\chi}$ are distinct primitive functions in the Selberg class with

$$
C_x(F_{\pm,\chi},F_{\pm,\chi})=\frac14\log\log x+O_\chi(1),\qquad
C_x(F_{+,\chi},F_{-,\chi})=-\frac14\log\log x+O_\chi(1).
$$

**Theorems 1.9, 1.10 and 1.11.** Every function in Theorems 1.3, 1.4 and 1.6, and every twist $F_{\pm,\chi}$, has infinitely many zeros with $b<\operatorname{Re}s<1$ for every $b<1-1/d-1/(100d(d-1))$, and the analogue of the density hypothesis fails for it at $\sigma=1-2/d$. For the functions with linear Euler factors in Theorem 1.6, every sufficiently large interval $(T,2T)$ contains $\gg T$ distinct ordinates of zeros with $1/2<\operatorname{Re}s<1$.

**Theorems 1.12 and 1.13.** For every real $d\ge40$, all sufficiently large $Q$ and every $0<a\le1/100$ there is an entire function of degree $2d$ in the Selberg class with gamma factor $Q^{2s}\Gamma(ds/2)\Gamma(ds/2+d/4)$ whose only zero in $\operatorname{Re}s>19/20$ is a simple zero at $1-a$. Thus real zeros can be arbitrarily close to $1$ in terms of the conductor. There is also an entire function $F$ of degree $2d$ in the class with $F(1)=0$, and its generalized von Mangoldt function satisfies $\sum_{n\le x}\Lambda_F(n)=-x+o(x)$, so the prime number theorem fails in the Selberg class.

**Theorem 1.14 and Corollary 1.15.** In degrees $5$ and $9$ there are entire functions in the Selberg class, with Euler factors as in Theorem 1.3, that satisfy the Riemann hypothesis, have only simple zeros and do not come from automorphic representations. In degree $9$ every twist by a primitive Dirichlet character has the same properties and the standard functional equation, so the character-twist conjecture of Piatetski-Shapiro fails for $\mathrm{GL}_9$ over $\mathbb Q$ even with the Riemann hypothesis for all unitary twists.

**Theorem 1.16 and Corollary 1.17.** For every real $d>3$ there are primitive entire functions of degree $d$ in the Selberg class, with real completely multiplicative coefficients and zeros of prescribed orders at any finite set of points in $0<\operatorname{Re}s<1$ invariant under $s\mapsto\bar s$ and $s\mapsto1-s$, for example at $2/5$ and $3/5$. Their diagonal prime sums are bounded. The Lindelöf hypothesis fails for these functions, for the functions in Theorems 1.3, 1.4 and 1.6 and for the twists $F_{\pm,\chi}$.

**Theorem 1.18.** For every real $d>4$ and $1/(d-2)<b\le1/2$ there is a primitive entire function of degree $d$ in the Selberg class whose completion has no zeros in $b\le\operatorname{Re}s\le1-b$. In particular it has no zeros on the critical line, so the analogues of the theorems of Hardy and Selberg on the zeros of the zeta function fail.

**Theorem 1.19.** Let $L_3$ and $L_4$ be the $L$-functions of the primitive odd quadratic characters of conductors $3$ and $4$. There are entire functions $U_3,U_4$ of degree $42$ in the Selberg class with $U_3L_4=U_4L_3$, $L_3\nmid U_3$ and $L_4\nmid U_4$. This function of degree $43$ has two different factorizations into primitive functions, and neither $L_3$ nor $L_4$ is a prime element of the Selberg class.

## Lean formalization

The Lean 4 formalization in [`lean/`](lean/) disproves both conjectures using the construction in version 2 of the paper. The theorem numbers in the Lean files refer to that version.

To build the formalization, run

```
cd lean
lake exe mathlib/cache get && ./fetch-grh-cache.sh && lake build
```

The primes in short intervals are counted with the Riemann hypothesis, from the `grh-compact` edition of [lsernau/grh-lean](https://github.com/lsernau/grh-lean). `fetch-grh-cache.sh` downloads its compiled files for Linux x86_64. Without this step `lake build` compiles that package from source.

[`lean/SelbergChallenge.lean`](lean/SelbergChallenge.lean) states the formalized results over Mathlib alone.
