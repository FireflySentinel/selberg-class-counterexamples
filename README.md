# Counterexamples to Selberg's orthogonality conjectures

[![Lean](https://github.com/FireflySentinel/selberg-orthogonality/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/selberg-orthogonality/actions/workflows/lean.yml)

Qiyuan (Alex) Gu

[Paper](paper/selberg.pdf) · [LaTeX source](paper/selberg.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25259392)

For two functions $F,G$ in the Selberg class with Dirichlet coefficients $a_F(n),a_G(n)$, write

$$
C_x(F,G)=\sum_{p\le x}\frac{a_F(p)\overline{a_G(p)}}{p}.
$$

Selberg conjectured that $C_x(P,P)=\log\log x+O(1)$ for every primitive function $P$ and that $C_x(P,Q)=O(1)$ for distinct primitive functions $P,Q$.

**Theorem.** There are distinct primitive functions $P,Q$ in the Selberg class and a positive constant $c$ such that, for infinitely many $x=2^j$,

$$
\min\bigl\lbrace C_x(P,P),\ C_x(Q,Q),\ -\operatorname{Re} C_x(P,Q)\bigr\rbrace\ge c\log x.
$$

The proof constructs two entire functions $F_+$ and $F_-$ of degree $101$ with the same functional equation. Both diagonal sums are asymptotic to $(\log 2)^{39}\log x$, and their mixed sum satisfies

$$
C_x(F_+,F_-)=-C_x(F_+,F_+)+O(1).
$$

In any primitive factorizations of $F_+$ and $F_-$, one can choose $P$ and $Q$ as in the theorem, one from each factorization.

## Lean formalization

The Lean 4 formalization is in `lean/`. To build it:

```
cd lean
lake exe mathlib/cache get && ./fetch-grh-cache.sh && lake build
```

The primes in short intervals are counted with the Riemann hypothesis, from the `grh-compact` edition of [lsernau/grh-lean](https://github.com/lsernau/grh-lean). `fetch-grh-cache.sh` downloads its compiled files for Linux x86_64. Without this step `lake build` compiles that package from source.

`lean/SelbergChallenge.lean` states the main results over Mathlib alone.
