# How cubic components constrain a minimal counterexample

[Carr, Lemma 0.1 and Corollary 0.1](https://arxiv.org/pdf/2605.22844) use minimality first in order and then in size. A proper nonempty subgraph of a counterexample chosen this way has minimum degree at most two. Otherwise the subgraph is a smaller counterexample, since a simple cycle there is still a simple cycle in the original graph.

The Lean input `Erdos64.Core.Critical` is exactly the minimum degree and proper subgraph condition. It tests every nonempty retained vertex set and every subgraph on the ambient type restricted to that set. The implication from choosing a smallest counterexample is the written observation above. The results below apply to any such critical graph.

**Prior work.** [Andrew Bisch (25 July 2026)](https://ajbisch.github.io/papers/erdos-gyarfas.html) proved the two-thirds bound and the unique degree-four common-neighbor conclusion for a pair of adjacent cubic vertices with all four remaining edges leading to higher-degree vertices. That paper also links a Lean verification. The proofs here recover these results. The component dichotomy below treats connected sets of arbitrary size. No novelty claim is intended.

## A short cycle with one higher-degree vertex

Write $C$ for the degree-three vertices, $H$ for the remaining vertices and $n=|C|+|H|$. For every natural number $k$, at least one of the following holds.

* $(5k+2)|C|\ge4kn$.
* There is a **simple cycle of length at most $k$ with exactly one vertex of degree greater than three**.

This is `Erdos64.Core.dichotomy`. It does not force the length to be a power of two.

**Proof.** A high-degree pair cannot be adjacent since deleting its edge would preserve minimum degree three. Also every vertex has a cubic neighbor by deleting that vertex. These are Carr's two local conditions. Together they already give $4|H|\le2|C|$, sharpening the $4/7$ count in [Carr, Theorem 0.1](https://arxiv.org/abs/2605.22844) to Bisch's **two-thirds bound**. The formal proof gets this from the dichotomy at $k=2$.

If $H$ is empty the first alternative holds. Otherwise take a connected component $S$ of the subgraph induced on $C$. Delete $S$. Some remaining vertex $v$ has at most two remaining neighbors, and it must belong to $H$ since no cubic vertex outside $S$ touches $S$. Thus at least $\deg(v)-2\ge2$ distinct vertices in $S$ are adjacent to $v$. Join two of them by a simple path inside $S$ and close through $v$. All vertices except $v$ are cubic, and this cycle has length at most $|S|+1$.

In the absence of the second alternative, every such $S$ has at least $k$ vertices. If $e_C$ counts edges inside $C$, connectivity gives $2k e_C\ge(2k-2)|C|$ for $k\ge1$. Counting edges between $C$ and $H$ gives $4|H|\le 3|C|-2e_C$. Combining yields the claim. In Lean the connected pieces are grown one vertex at a time and removed by strong induction.

For a power-free critical graph, $k=4$ shows that **either at least $8/11$ of its vertices are cubic or it has a triangle with precisely one high-degree vertex**. A square is already forbidden. In the bipartite case $k=5$ gives at least $20/27$ since odd cycles and squares are excluded.

## Two local exclusions

* If $x,y$ are adjacent cubic vertices and neither has any other cubic neighbor, then they share a degree-four neighbor. Removing the pair must lower an outside degree to at most two, so both deleted edges hit the same degree-four vertex. In a square-free graph this common neighbor is unique.
* In a square-free critical graph **every vertex has a cubic vertex at distance exactly two**. Delete the vertex and all its neighbors. This leaves some vertices, since a universal vertex would force any neighbor of degree at least three to share two distinct neighbors with it, giving a square. Every outside vertex loses at most one edge by the same square obstruction. The vertex whose remaining degree drops below three must have been cubic.

For a high-degree center $v$ the intermediate neighbor in this last statement must itself be cubic. In particular one degree-four vertex cannot support two disjoint pairs of the first kind. All four neighbors would already have their only cubic neighbor inside the star.

## Reproduction

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-core.sh` from `erdos-64/` with the repository pin. [CoreProfile.lean](CoreProfile.lean) proves the component result, the counting dichotomy, the two-thirds and eight-elevenths corollaries, and the pair and distance-two statements. The bipartite substitution and combined local observations are written consequences. [The log](CoreProfile.log) records the axioms. No enumeration or assumption that the entire graph is cubic enters these checks. No priority claim is made.
