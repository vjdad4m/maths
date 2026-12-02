# Exact k-forcing on complete bipartite graphs

For nonempty parts of sizes p and q, the checked value at every natural k is

```text
F_k(K_{p,q}) = max(1, p + q − min(k,p) − min(k,q)).
```

A set forces precisely when it contains a blue vertex and leaves at most k white vertices per side. Too many white on one side form a barrier: any vertex adjacent to one sees all of them. Conversely a blue vertex forces the opposite side, and a blue vertex from that side can then force the rest.

For a star with q≥3 leaves, connected zero forcing is q, ordinary zero forcing is q−1, and two-forcing is q−2. Two initial blue vertices in a connected seed must include the center, and all but one leaf must be blue. The three-leaf star certifies sharpness both for the additive one in [row 719](README.md) and for the additive two in [row 879](README.md).

Lean verifies `force_iff`, `exact_k`, and `three_leaf_star` with standard axioms only.
