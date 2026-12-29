> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# erdos-454-lean

Zero-import Lean 4.37.1 formalization of the convex-hull lower bound for Erdos Problem #454 (Pomerance 1979).

## Problem Statement

Let $p_1 < p_2 < \dots$ be the primes ($p_1 = 2$, $p_k$ odd for $k \ge 2$), and define

$$f(n) = \min_{0 < i < n} (p_{n+i} + p_{n-i}).$$

Erdos Problem #454 asks whether $\limsup_{n \to \infty} (f(n) - 2p_n) = \infty$.
Pomerance (1979) proved that

$$\limsup_{n \to \infty} (f(n) - 2p_n) \ge 2$$

using the lower convex hull of the points $(k, p_k)$.

## Formalized Results (`Erdos454Hull.lean`)

- **Toolchain:** Lean `4.37.1` (`-DautoImplicit=false`), zero imports (pure Lean core; no Mathlib or `Std`).
- **Axioms:** Every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`. Zero `sorry`, zero custom axioms, zero `native_decide`.

Theorems:
1. `hull_depth_lower_bound`: If a rational line `(num / den) * (k - n) + a n + d` lies on or below `a k` for all `k` in `[1, 2n - 1] \ {n}`, then `2 * a n + 2 * d <= a (n + i) + a (n - i)` for all `0 < i < n`.
2. `strict_hull_vertex_ge_two`: Parity lift showing that if `a k % 2 = 1` for all `k >= 2`, strict convexity at `n` on `0 < i < n - 1` plus endpoint margin `>= 2` at `i = n - 1` implies `2 * a n + 2 <= a (n + i) + a (n - i)` for all `0 < i < n`.
3. `exists_supporting_hull_vertex`: For any superlinear `a : Nat -> Nat` and any `M >= 2`, there exists `n >= M` with `2 * a n < a (n + i) + a (n - i)` for all `0 < i < n` and `2 * a n + 2 <= a (2 * n - 1) + a 1`.
4. `erdos454_limsup_ge_two`: Combines (2) and (3) to prove that for any superlinear sequence `a : Nat -> Nat` that is odd from index 2 onward, there are arbitrarily large `n` such that `2 * a n + 2 <= a (n + i) + a (n - i)` for all `0 < i < n`.

## Empirical C++ Sweep (Auxiliary)

A standalone C++ sieve (`LIMIT = 2,000,000`, `max_n = 74,466`) finds:
- Record: `n = 63536` (`p_n = 794249`), `f(n) - 2 * p_n = +68`
- Counts: `38,695` indices with `f(n) - 2 * p_n >= 0`, `35,839` indices with `f(n) - 2 * p_n >= 2`.

## Verify Locally

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false Erdos454Hull.lean
sha256sum -c SHA256SUMS.txt
```

## License

MIT. Author: [@staccoverflow](https://x.com/staccoverflow).
