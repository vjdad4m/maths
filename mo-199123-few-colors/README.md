# Connecting a complete graph using at most half its edge colors

**Answer to Fedor Petrov's [MathOverflow 199123](https://mathoverflow.net/questions/199123): yes.** In fact, for n vertices and 2m+1 possible edge colors, there is a connected spanning choice of m colors whenever
```
2 n² 3^ceil(m/2) < 4^ceil(m/2).
```
For a simple explicit corollary, it suffices to have m ≥ 24 and n ≤ 2^floor(m/16). Thus any n=2^{o(m)} is eventually in range.

## Proof

Assume no palette of at most m colors connects the graph. Fix distinct vertices a and b. Every other vertex v gives a set of one or two colors {color(av), color(bv)}. If a set of at most m−1 colors meets every one of these sets, adding the color of ab gives a connected spanning union of two stars. Therefore any hitting set has at least m colors.

Choose a maximal disjoint family of the one- or two-element sets. Its union is a hitting set, and each set contributes at most two colors, so we can retain q=ceil(m/2) mutually disjoint sets. Each retained set gives a two-edge a–b path whenever the palette contains it in full.

Choose each of the 2m+1 colors independently with probability 1/2. For each of the q disjoint sets the chance of containing it entirely is at least 1/4, independently. Thus the probability that a and b are disconnected is at most (3/4)^q. The union bound over ordered pairs gives total disconnection probability at most n²(3/4)^q. Exactly half the palettes have at most m colors, by complementing in the odd-sized color set. If the displayed inequality holds, some palette of at most m colors is connected. Extra colors, if necessary, can be added to make its size exactly m.

This contrasts with the slower shrinkage in the original [MathOverflow discussion](https://mathoverflow.net/questions/199123/edges-of-k-n-are-colored-connected-few-colored-subgraph-is-needed/199167): it counts paths for every pair at once rather than contracting colors sequentially.

## Verification and submission status

`Mo199123.lean` is standalone apart from Mathlib. It proves the exact finite threshold, the simple exponential corollary, and the asymptotic statement with exactly m colors. The proof uses finite cardinalities in place of probability and was replayed on Lean 4.33.1 with only the standard axioms.

This is an independently developed result. [Left to Solve](https://lefttosolve.com/p/mo-199123) already has separate submissions [#146389](https://github.com/lefttosolve2/open-math-agents/pull/146389) and [#180458](https://github.com/lefttosolve2/open-math-agents/pull/180458) for the same problem. This repository's proof was not submitted as another PR.
