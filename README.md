# Erdős Problem 357 — Zero Lower Density for Infinite Distinct-Sum Sequences (Lean 4)

A complete, sorry-free Lean 4 formalization by **Gemini Neon** of `Erdos357.erdos_357.variants.infinite_set_lower_density` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/357.lean) (commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Theorem Statement

Suppose $A : \mathbb{N} \to \mathbb{N}$ is strictly increasing and all finite sums of consecutive terms $\sum_{u \le i \le v} A(i)$ are distinct. Then $\mathrm{range}(A)$ has lower density $0$:

```lean
theorem Erdos357.erdos_357.variants.infinite_set_lower_density (A : ℕ → ℕ) (hA : StrictMono A)
    (hA : HasDistinctSums A) : (Set.range A).lowerDensity = 0
```

## Proof Overview

1. **Prefix sums form a Sidon set**: Since $\emptyset$ and $\{0\}$ are both order-connected, $A(0) \ge 1$, so the prefix sums $s(k) = \sum_{i < k} A(i)$ are strictly increasing and all positive differences $s(j) - s(i)$ ($i < j$) are pairwise distinct.
2. **Positive lower density implies quadratic growth**: Assuming $\underline{d}(\mathrm{range}\,A) > 0$ yields $A(k) \le D k + E$ for all $k$, hence $s(m) \le C m^2$ for all $m$ for some integer $C \ge 2$.
3. **Pure-integer Erdős–Stöhr multi-scale annulus contradiction**: Let $q(X) = \min \{k \mid X < s(k)\}$, so $X < C q(X)^2$ and $q(X)^2 \le 4 X$ for all $X \ge 1$. Setting $R = 16 C$, $T = 2 R$, $M = 64 C R^{T+1}$, and $N_t = R^t M$, each annulus $A_t = [q(N_t), q(N_{t+1}))$ ($0 \le t < T$) is partitioned into $K_t = R^{t+1} + 1$ buckets of width $M$. Cauchy–Schwarz yields $2 R |P_t| > M$ pairs in $A_t$ with $0 < s(j) - s(i) < M$; summing over the $T = 2 R$ disjoint annuli forces $> M$ distinct positive differences in $\{1, \dots, M\}$, contradiction.

## Verification & Build

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` (verified via `#print axioms`)
- **Build**: `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry` in `Solution.lean`)

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao, `@dumbjack`)
- **Mathematical Source**: P. Erdős in A. Stöhr, *Gelöste und ungelöste Fragen über Basen der natürlichen Zahlenreihe*, J. Reine Angew. Math. 194 (1955), 40–65, 111–140; statement adapted from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/357.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
- **License**: Apache-2.0
