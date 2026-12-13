# Two low-degree vertices in every two-step projection

A **smallest counterexample** here has the least order among all nonempty finite simple graphs of minimum degree at least three without a power-of-two cycle. In applying subgraph criticality, choose a graph with the fewest edges among these. The Lean hypothesis `Smaller V` says that every qualifying graph on fewer than $|V|$ vertices has the desired cycle. It ranges over arbitrary graphs, even when the original graph is cubic and bipartite.

## The restriction

Let $S$ be **any** set of at least two vertices. For each outside vertex with exactly two neighbors in $S$, put an edge between those neighbors. In a smallest counterexample this graph has **at least two different vertices of degree at most two**. This conclusion holds even if some original edges are deleted before making the projection, because the graph with deleted edges still has no such cycle. In particular, one can choose just two neighbors of a vertex with more contacts by deleting its other incidences to $S$.

* [TwoStep.lean](TwoStep.lean) checks that parallel edges give a square. Every simple projected cycle of length $r$ lifts to a simple cycle of length exactly $2r$. Its branches are distinct, and an outside vertex cannot appear on two different edges of the cycle. Thus a nonempty proper branch set must have at least one vertex of projected degree at most two.
* [TwoBranches.lean](TwoBranches.lean) checks the stronger two-vertex statement, `two_branches`. Suppose only $a$ has degree at most two. Then $s=|S|\ge4$ by simplicity. At least $3(s-1)/2>s$ vertices outside $S$ supply edges. Consequently two copies of the projection have fewer vertices than the original graph.
* If $a$ has degree two, join the two copies of $a$ by a bridge. The resulting smaller graph has minimum degree at least three, and every simple cycle stays in one copy. This contradicts the lifting property. If $a$ has degree zero or one, erase it first. At most one other vertex has lost an edge, and that vertex still has degree at least two. Either the reduced projection already has minimum degree three or the bridge argument applies there.

This uses the doubling idea of [Ducoffe and Dumitru, Lemma 3.5 and Theorem 3.8](https://arxiv.org/pdf/2609.28594) and the two-copy idea of their Theorem 4.2. Their first projection takes the higher-degree vertices as branches. Their Corollary 3.6 already rules out the paired case below. No claim of priority is made.

## Higher-degree vertices and paired cubic components

Let $H$ be the vertices of degree at least four, and $C$ the cubic vertices. Use [subgraph criticality](CoreProfile.md). The vertices in $H$ are independent, and every vertex has a cubic neighbor. If $|H|\ge2$, apply the preceding result to $S=H$. Each of the two low-degree branches has at least two neighbors whose **only** high neighbor is that branch. All four of these neighbors are different and have exactly two cubic neighbors each. This is `two_hubs` together with independence and the definition of a private pair. For $|H|=1$, the single branch also has a private pair.

In particular the cubic subgraph cannot consist just of pairs. Every cubic vertex in such a pair would have two high neighbors. [PairHubs.lean](PairHubs.lean) checks this exclusion as `paired_power` and separately proves the following description **without** order minimality, assuming only criticality, no power-of-two cycle and the pair condition.

1. Each cubic pair shares a degree-four hub. Two possible hubs would give a square. A hub owning two pairs would have no cubic vertex at distance exactly two, contradicting the star lemma.
2. Thus $|C|\le2|H|$. Counting edges from $C$ to $H$ gives $2|C|\ge4|H|$. Equality forces one pair per hub and degree four at every hub. The triangles partition the vertices.
3. Each cubic vertex labels an arc from its other high neighbor to its own hub. Every hub receives two arcs and sends two. Loops are excluded. Parallel arcs, even with opposite directions, would give a square in the original graph. Lean checks the port sets, unique endpoints and underlying graph in `two_ports`, `hub_balance`, `endpoints`, `no_parallel` and `forget_arrows`.
4. A directed pentagon alone would give lengths 10 through 15 and miss every power of two. The exact doubling lift works on an **undirected** cycle even when it changes orientation. It uses one outside vertex per edge and visits each hub once. In triangle language two incoming edges use both spokes, two outgoing edges use no spokes, and a mixed turn uses one.

## Cubic bipartite graphs

[Parity.lean](Parity.lean) proves `cubic_bipartite`. A cubic bipartite graph **cannot be a smallest counterexample among all graphs**. This does not prove the conjecture for cubic bipartite graphs considered on their own. The smaller graph in the argument can be nonbipartite.

Let $A,B$ be the two parts. They have the same size by counting edges. Fix $b\in B$ and record the parity of the number of contacts of each vertex in $B\setminus\{b\}$ with a subset of $A$. There are more subsets than parity records. The symmetric difference $S$ of two subsets with the same record is nonempty, and every row outside $b$ meets it in zero or two vertices. It cannot be a singleton because each selected vertex has three distinct neighbors.

If the row at $b$ is odd, delete just one edge from $b$ to $S$. All rows now meet $S$ in zero or two vertices. Every member of $S$ except possibly the endpoint of the deleted edge has three projected edges, contradicting the two-vertex restriction. This is a one-exception use of the binary suppression method in [the MathLab paper, §6](https://hexagonmath.org/pdf/2612.01080v1). The proof uses no finite search.

## Reproduction and scope

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-core.sh` from this directory. [CoreProfile.log](CoreProfile.log) records the Lean version and axiom checks. All four modules use the same simple-cycle predicate on mathlib walks. Selecting a smallest counterexample, and the resulting interpretation of the hypotheses, are written steps. The arguments do not exclude general nonbipartite cubic graphs or general bipartite graphs with higher degrees.
