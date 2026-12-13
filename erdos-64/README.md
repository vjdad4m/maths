# Erdős #64 · Power-of-two cycles

[Erdős–Gyárfás](https://www.erdosproblems.com/64) asks whether every nonempty finite simple graph with minimum degree at least three contains a simple cycle of length $2^k$ for some $k\ge2$. This remains open here. A *power-free* graph avoids all those lengths. All cycles below allow chords.

## Minimal counterexamples and higher degrees

[CoreProfile.md](CoreProfile.md) gives a Lean-checked dichotomy under the proper subgraph condition of a minimal counterexample. For every $k$, at least a fraction $4k/(5k+2)$ of the vertices are cubic or there is a simple cycle of length at most $k$ with exactly one higher-degree vertex. Thus at least two thirds are cubic. Without such a triangle, at least $8/11$ are cubic. Lean also checks the cubic-pair and distance-two obstructions. Run `MATHLIB=/absolute/path/to/mathlib4 ./check-core.sh` here.

[Two-step projections](TwoBranches.md) give a further Lean-checked restriction. In a smallest counterexample, take **any** set of at least two vertices and join pairs represented by outside vertices with exactly those two neighbors in the set. At least two vertices in this projection have degree at most two. This excludes a cubic subgraph consisting of pairs and, by a parity argument, excludes cubic bipartite graphs as smallest counterexamples **among all graphs**. The smaller graph can be nonbipartite. This leaves the cubic bipartite case itself open.

[Nearly bipartite cuts](NearCut.md) give a written exclusion of cubic **smallest counterexamples among all graphs** having equal parts with exactly one internal edge in each. Lean checks a neighborhood expansion bound, the three-color constraint on the cut and the two-step projection applied twice. The pairing argument is written. [Computational controls](ProjectionControls.md) show why a single projection can fail.

## A fixed girth cutoff for bounded degree ratios

[Repeatedly joining simple paths](PathBlocks.md) gives a written proof that **girth greater than 256 suffices** for a single power-of-two cycle when the maximum degree is at most four times the minimum degree, including cubic graphs. For arbitrary degrees the cutoff grows logarithmically in the ratio of maximum to minimum degree. Lean checks the scale arithmetic and conditional numerical induction. The graph argument remains on paper. Run `MATHLIB=/absolute/path/to/mathlib4 ./check-blocks.sh` here.

The [triangle extension](TriangleBlocks.md) handles some graphs of girth three. Start with a cubic graph of girth greater than 1024 and replace any set of vertices meeting every 50-vertex path by triangles. The written proof uses paths of different lengths in the starting graph that contribute exactly 512 edges each in the final cycle. Lean checks the length adjustment and scale bounds.

[OddRims.md](OddRims.md) allows isolated or frequent triangle and pentagon replacements in a graph of minimum degree three, maximum degree five and girth greater than 2048. For example, any number of marked degree-five vertices more than 80 edges apart may be replaced by pentagons in arbitrary port order. It also gives versions for other bounded odd lengths. Lean checks both arc choices and the lift to a vertex-simple cycle under the stated route and length hypotheses. The path sampling and iteration are written arguments.

## Prescribed cycles at doubly logarithmic girth

[TreeWalks.md](TreeWalks.md) proves in Lean that a graph of minimum degree at least three on at most $2^m$ vertices has a **simple cycle of length exactly $2^k$** if $2^k\ge36(m+12)$ and every cycle is longer than $6k+48$. In particular any counterexample has girth $O(\log\log |V|)$. Lean also checks an interval of even lengths and a criterion independent of the order. Run `MATHLIB=/absolute/path/to/mathlib4 ./check-tree.sh` here.

A [written extension](TreeWalks.md#6-many-short-cycles-a-written-consequence) forces a power-of-two cycle if deleting at most one thirteenth of the edges removes all cycles through a larger doubly logarithmic cutoff. The completion and probability argument in this extension remain outside Lean. The case with many short cycles is open.

## A single cycle from a pentagon factor

[Pentagonal.md](Pentagonal.md) proves in Lean that a finite nonempty cubic graph with a spanning collection of vertex-disjoint pentagons has a **single power-of-two cycle**. The proof permits arbitrary rotations and has no girth or order threshold. Combined with Corollary 9.5 of the MathLab manuscript this settles the vertex-transitive cubic case of girth five. The external corollary is used only for that written consequence. Run `MATHLIB=/absolute/path/to/mathlib4 ./check-pentagons.sh` here.

A [written extension](MixedPentagons.md) allows the pentagons to **overlap** and permits triangles. It only requires each vertex of the cubic graph to lie on a pentagon. Lean checks the long-length calculation. A separate local audit checks the costs and short obstructions. The mixed graph argument is on paper.

A [further written extension](Singleton.md) allows one exceptional vertex of **arbitrary degree at least three** if every other vertex has degree three and lies on a pentagon avoiding that vertex. A local example defeats the original forward rule. The extension changes an earlier turn and uses a separate obstruction audit.

The [exceptional-edge argument](ExceptionalEdge.md) allows **two adjacent vertices on no pentagon** in a cubic graph, provided every other vertex lies on a pentagon. Lean checks the long-return arithmetic. A finite Python audit and a written argument handle rerouting at the exceptional edge.

## A single cycle at large girth

[Walks.md](Walks.md) proves in Lean that a graph of minimum degree at least three has a **single simple cycle** of length $2^e$ with $6\le e\le k+5$ whenever $2|E|<2^{k(k+1)/2}$ and every cycle is longer than $6k+28$. Thus every power-free graph in the problem has girth $O(\sqrt{\log |V|})$. This result allows arbitrary degrees and disconnected graphs. It does not settle the short-cycle case.

The [edge-deletion extension](Walks.md#robustness-under-deletion) also forces a single power-of-two cycle when deleting a small set of edges removes all the short cycles. In particular any counterexample with $d=2|E|$ would have at least $1+\lfloor d/(8(6k+28)(2^{k+4}-1))\rfloor$ pairwise edge-disjoint cycles of length at most $6k+28$ whenever $4d<2^{k(k+1)/2}$. Run `MATHLIB=/absolute/path/to/mathlib4 ./check-walks.sh` here to check all six modules and their axiom reports.

## Cubic bipartite bounds

**Result and limits.** A conditional Lean proof gives at least **144 vertices** for any power-free **cubic bipartite** graph, assuming a finite exclusion through 34. The weaker input through 32 gives **136 vertices**. There is no connectivity assumption on the cubic bipartite graph. An independent C++ enumeration and a widened version of the supplied path search agree through 34. Lean checks the finite exclusions at every even order from 4 through 16. They give an unconditional lower bound of **72 vertices** for the cubic bipartite case in Lean. This is below the published computational bounds. The larger enumerations remain outside the Lean kernel. [Separate checked SAT refutations](Validation.md) cover orders 4, 6, 8 and 10. Larger orders have no separate checked SAT refutation here. No priority claim is made.

## A bound for claw-free cubic graphs

[A written proof](ClawFree.md) gives at least **1,206 vertices** for a power-free claw-free cubic graph. It contracts triangles and counts layers from a vertex or a carefully chosen pentagon. [Lean](ClawFree.lean) checks the length restrictions, a binary branching argument and the conditional layer inequalities. The graph reduction and incidence counts remain on paper. The proof builds on [the 2014 bound of 114](https://doi.org/10.7151/dmgt.1732). A [December 2026 preprint](https://isitsolved.com/journal/2612.00779) reports a computational bound of 612. No priority claim is made.

[The ring argument](Rings.md) excludes every order when the contracted cubic graph has a spanning collection of vertex-disjoint cycles of length at most 32. The number of cycles in this collection is unrestricted. A [separate argument using chord positions](Chords.md) excludes every order when the contracted graph has a cycle covering at least $36/37$ of its vertices. Both graph arguments are written proofs with conditional numerical lemmas checked in Lean.

[Counting chords and two-edge paths](Ears.md) sharpens the coverage threshold to **$6/7$** by a written proof. For the same claw-free cubic case, [a longest-path reduction](Rotations.lean) and [a count at a shortest cycle longer than 512](Ports.md) give a **computational lower bound of 3,450 vertices**. Two searches found no permitted rim with the required Hamiltonian endpoint condition through length 512. Lean proves the reduction to this finite test and the conditional count. The search results, incidence arguments and triangle contraction remain outside the kernel. A [577-vertex example](audit_endpoint.py) shows the limit of the endpoint condition. Reproduce the checks with [these commands](Ears.md#6-reproducing-the-finite-premise).

## A power of two as a sum of cycle lengths

[The packing argument](Packing.md) now gives a [Lean theorem for the full input class](SimplePacking.lean). In any nonempty finite simple graph of minimum degree at least three, one may **avoid any prescribed edge** and still find pairwise edge-disjoint simple cycles whose **total** length is a power of two. It also permits prescribed sets of incident edges up to a size determined by the graph. The proof uses no search or connectivity assumption.

In particular, a counterexample must contain two edge-disjoint cycles whose lengths have incomparable odd parts after deleting any one edge. The odd part is the integer left after removing all factors of two. The theorem `Erdos64.power_or_separated` gives the original single-cycle conclusion or this necessary condition. A [24-vertex control](Packing.md#testing-the-gap) satisfies both alternatives. Run `MATHLIB=/absolute/path/to/mathlib4 ./check-packing.sh` in this directory to reproduce the proofs and audits.

## What the search tests

For every even $n$ from 4 through 34, take **connected** simple graphs on $n$ vertices having **exactly two degree-two vertices**, with every other vertex of degree three. There are $3n/2-1$ edges. The auxiliary graphs need not be bipartite or biconnected. The degree sum forces even order, and no smaller simple graph has these degrees.

The search excludes only lengths **4, 8 and 16**, including at orders 32 and 34. This enlarges the set of possible survivors. A zero count therefore rules out every power-free example in the stated class. A positive count would require checking longer powers too. With all three lengths prohibited, the [search through 34](results-34.txt) found zero completions in 1,868,701,926 states. The [earlier run through 32](results-32.txt) also found zero completions in 589,277,082 states. Counts refer to branches, which can include isomorphic copies.

### Why these cases suffice

For a graph of maximum degree at most three define the total deficit as $\sum_v(3-\deg v)$. Consider a smallest nonempty power-free graph of deficit one or two within the cutoff. A component of positive deficit shows it must be connected. A vertex of degree zero is impossible. If there is a leaf, deleting it changes deficit two to one. If the deficit is one, deleting its unique degree-two vertex changes the deficit to two. Both deletions leave a smaller nonempty graph. Thus a minimum example has two distinct degree-two vertices, so the search covers it. This argument handles both disconnected inputs and the case in which two losses occur at one vertex. A cubic graph within the cutoff also cannot be power-free, since deleting one edge gives deficit two.

### Independent enumeration

[The checker](induced.cpp) constructs **induced prefixes**. Each step creates one vertex together with *all* its neighbours in the prefix. Existing edges and nonedges never change. This differs from fixing all outgoing edges of each old vertex, which is the common traversal in the two supplied implementations.

1. Start with a chosen defect as vertex 0, with two slots. Each subsequent vertex starts with three slots minus its number of older neighbours. A bit records whether one more defect is still required.
2. Take the least vertex $v$ with a free slot. If it is a non-root with one slot and the bit is set, one branch retires the slot and clears the bit. In all other branches give $v$ a new neighbour whose other older neighbours are an arbitrary subset of at most two other open vertices. A connected target admits this order by giving the next label to an as-yet unseen neighbour of $v$. A second defect with two slots first receives its one remaining neighbour, then retires its last slot.
3. An empty frontier can only complete the current graph. Accept it exactly when the bit is clear. With $r$ vertices left to introduce, more than $3r$ open slots after allowing for the spare defect cannot be filled.
4. A new forbidden cycle exists exactly when two chosen parents already have a simple path of length 2, 6 or 14. A depth-limited search tracks visited vertices by value and checks all pairs of parents. A cycle with chords is still detected.
5. Two optional symmetry reductions are disabled together by `--plain`. If $v$ has two new neighbours, put first the one whose largest other neighbour in the old prefix has the higher label, taking the empty maximum as smallest. The second may also join the first. Equal current neighbourhoods among candidate vertices allow their labels to be swapped, since both candidates are unprocessed non-roots with the same number of slots. For the first child prefer the **higher** such label, which can only increase the ceiling for the second child. For the second prefer the lower available label. The preceding child of $v$ cannot be confused with an older candidate by this rule. It is adjacent to $v$, whose one original neighbour was already retired. These choices preserve at least one labelling of every target.
6. At prefix size 12 the search saves whole states and distributes them among workers. Each worker has its own adjacency array and counters. The split has no effect on the set searched.

[The Python audit](audit.py) independently enumerates all labelled edge sets with prescribed defects at vertices 0 and 1 through order 8. After expanding every emitted graph over degree-preserving relabellings it compares the **entire sets** in both modes for caps 0, 4, 8 and 16. At order 8 there are 10,080 connected labelled examples without cycle restrictions and 360 after forbidding 4-cycles. With only 4 and 8 forbidden the 24-vertex control gives 16,177 completed branches. The latter count is specific to this traversal.

### What Lean verifies about the search

[Prefix.lean](Prefix.lean) defines a proof tree `Refuted` for a fixed order. Its soundness theorem rules out every completion of the given induced prefix. At a split one may choose any open vertex and prescribe the fresh label. Swapping unseen vertices preserves all edges and nonedges in the prefix. This justifies taking a single fresh label and branching over sets of parents. The proof also covers the option to retire the second defect, including after the last vertex is introduced.

The kernel checks the slot bound by counting edges across the cut. It checks path pruning by adding a fresh vertex to an injective path of length 2, 6 or 14. A sealed frontier rules out a completion only if the prefix is proper or the second defect remains unretired. Two further rules justify ordering siblings by any score on their old parents and reusing a proof under a prefix isomorphism. The latter includes swapping unretired non-root vertices with identical neighbourhoods.

[Replay.lean](Replay.lean) verifies the first two orders by normalizing the complete Boolean checker. [Split.lean](Split.lean) checks larger proofs one node at a time. At each split Lean verifies the frontier, the option to retire a defect, and all required children. A missing child must be ruled out by a verified path. [Orders.lean](Orders.lean) combines the kernel proofs to give the unconditional theorem `Erdos64.Prefix.Split.labelled_ten : LabelledSearch 10`. The external generator supplies proposed proof terms. Neither zero counts nor SAT solver outputs are hypotheses of this theorem.

The extended replays in [Twelve.lean](Twelve.lean) and [Fourteen.lean](Fourteen.lean) prove `LabelledSearch 12` and `LabelledSearch 14`. They give unconditional lower bounds of 56 and 62, respectively, in the cubic bipartite case. The compact replay in [Sixteen.lean](Sixteen.lean) proves `LabelledSearch 16` and the unconditional theorem `Erdos64.Prefix.Split.bipartite_72`. Its two extra rules check [sets of mutually incompatible parents](Conflict.lean) and [permutations between prefixes](Transfer.lean). The conditional theorem `above_sixteen_bipartite_144` still requires root refutations for the **nine even orders from 18 through 34**.

## Reduction by counting preimages of Hamming balls

The suppression argument builds on [MathLab, §6, Lemma 6.1 and Theorem 6.2](https://hexagonmath.org/pdf/2612.01080v1#page=10). That source reports a biconnected search through 24, and gives 100 or 108 depending on the other computational inputs. An earlier argument used the [Ducoffe–Dumitru cubic search through 48](https://arxiv.org/abs/2609.28594) in the singular case. For 136, that argument needs the cubic exclusion only through order 44, since $\lfloor 2\cdot67/3\rfloor=44$. The argument below removes this dependency entirely.

Take $t=34$ or $t=36$ and assume the connected exclusion through $t-2$. Let $M$ be the binary biadjacency matrix of a power-free cubic bipartite graph. The two parts have equal size $m$ by counting incidences. For any nonzero column indicator $x$, retain the incidences from its support. A row with odd sum contributes a 1 to $Mx$. If there are at most two odd rows, discard one selected incidence at each. Each remaining row has zero or two selected entries. Replace each pair by an edge on the support. The result is simple because a repeated pair would be a 4-cycle. Each simple cycle lifts to one of twice its length using distinct rows as intermediate vertices. Thus the suppressed graph is power-free.

* If $|Mx|=0$ or 2, the support has even size by parity of the column weights. Suppression yields a cubic graph or a graph of total deficit two, including a possible leaf. The preceding reduction forces $|x|\ge t$.
* If $Mx=e_i$, choose a selected column incident to row $i$ and remove it. The remaining support has syndrome of weight two, so $|x|\ge t+1$.

For each binary $y$ of length $m$, put $S_y=\{x: |Mx+y|\le1\}$. Each $x$ lies in exactly $m+1$ lists, so the mean list size is $m+1$. Distinct words in any list differ in at least $t$ places by the preceding argument. In a list of size $q$, each coordinate contributes $w(q-w)\le q^2/4$ to the sum of unordered distances. Hence
$$2t q(q-1)\le m q^2.$$
If $0<m<2t$ and $q\ge m+1$, cancellation gives $(2t-m)q\le2t$. Using $q\ge m+1$ forces $m=2t-1$, $q=2t$ and equality throughout. No list can be larger than average, so **all lists have size $2t$** and all distinct pairs have distance $t$.

For any attained $y$, fix a preimage. A word in $S_y$ with a different image would have a unit syndrome difference and hence distance at least $t+1$ from this preimage. So every nonempty fibre has size $2t$, which must divide $2^{2t-1}$. This fails in both cases because 68 and 72 each have an odd prime factor. We conclude $m\ge 2t$, giving at least $4t$ vertices without assuming that $M$ is invertible. The argument works for even $t$ with $2t\nmid 2^{2t-1}$.

### The exception when $2t$ is a power of two

The equality argument also gives a bound for **all** even $t$. If the order is below $4t$, it must be exactly $4t-2$, and the zero fibre has $2t$ elements. Choose any two distinct elements of this fibre. Their difference has weight exactly $t$ and syndrome zero. Suppressing its support gives a power-free cubic graph on $t$ vertices. [BinaryReduction.lean](BinaryReduction.lean) records this obstruction as the failure of `Exclusion 0 t` in `bipartite_alternative`.

At $t=14$ the divisibility test gives 56. At $t=16$, divisibility holds and the order bound is 62. To exclude equality one could rule out a power-free cubic graph on 16 vertices. The checked exclusion through order 16 in the two-deficit class gives 72 directly by taking $t=18$, since 36 does not divide $2^{35}$.

## Independent sets without minimality

In an arbitrary cubic power-free graph on $2a+d$ vertices, take an independent set of size $a$ as columns and the remaining $a+d$ vertices as rows. Each column still has weight three and each row has weight at most three. Edges between rows do not affect suppression. The same count gives a list of size at least $k=\lfloor(a+d)/2^d\rfloor+1$. Choosing exactly $k$ words and rounding the contribution of each coordinate **before** summing gives the necessary inequality
$$t k(k-1)\le 2a\lfloor k^2/4\rfloor.$$
The following conditional bounds hold for every power-free cubic graph in the indicated ranges, without any minimum-order assumption.

| Exclusion through | Order $n$ | Independence number |
|---:|---|---|
| 32 | $6\le n\le130$ | $\alpha\le n/2-2$ |
| 32 | $28\le n\le104$ | $\alpha\le n/2-3$ |
| 34 | $6\le n\le138$ | $\alpha\le n/2-2$ |
| 34 | $28\le n\le110$ | $\alpha\le n/2-3$ |

For example, $a=64,d=2,t=34$ gives $k=17$, requiring $9248\le9216$. Any independent set of at least 64 vertices at order 130 would contain a subset of the forbidden size. [Rectangular.lean](Rectangular.lean) proves the inequality and checks the ranges by kernel reduction, with the last case at 138 handled separately below.

### An equality case at 138 vertices

Under the stronger hypothesis of exclusion through 34, take $t=36$ and suppose an independent set has size 68 in a cubic counterexample of order 138. Among the 70 rows at least one has three incidences with the set, since $3 \cdot 68 > 2 \cdot 70$. Restrict each radius-one list by disallowing a change in that row. The mean list size drops from $71/4$ to $70/4$, so choose 18 words in one list. Their distance lower bound gives $36 \binom{18}{2}=5508$, exactly the maximum $68 \cdot 9^2$. Each of the 68 coordinates therefore occurs nine times. The chosen row counts 27 incidences over the 18 words. This is impossible because all 18 row counts have the same parity. [Boundary.lean](Boundary.lean) proves the resulting bound $\alpha\le67$.

## Reproduction

Use a C++17 compiler with OpenMP and Python 3.10 or later. The search defaults to four threads. Results are deterministic across thread counts.

```sh
cd erdos-64
OMP_NUM_THREADS=7 ./replay.sh 32
OMP_NUM_THREADS=8 ./replay.sh 34
```

The formal part uses Lean and Mathlib **v4.19.0**. With a built checkout of this Mathlib release and its dependencies, run the following in the same directory.

```sh
MATHLIB=/absolute/path/to/mathlib4 ./check-lean.sh
```

The default command verifies the first four even orders through 10. Choose one of the following options for the longer replays. Each additional order uses seven parallel Lean workers.

```sh
MATHLIB=/absolute/path/to/mathlib4 ./check-lean.sh --through12
MATHLIB=/absolute/path/to/mathlib4 ./check-lean.sh --through14
MATHLIB=/absolute/path/to/mathlib4 ./check-lean.sh --through16
```

[BinaryReduction.lean](BinaryReduction.lean) includes the original two-hypothesis route and the stronger one-hypothesis theorem `ordinary_bipartite_136`. [Connected.lean](Connected.lean) proves that the connected search covers the total-deficit hypothesis and gives the end-to-end implication `connected_bipartite_136` from `ConnectedSearch 32`. [Labelled.lean](Labelled.lean) expresses the remaining finite hypothesis on Boolean adjacency matrices with the two defects at labels 0 and 1. The two final implications are `labelled_bipartite_136` from `LabelledSearch 32` and `labelled_bipartite_144` from `LabelledSearch 34`. The formal cycle predicate is an injection of cyclically indexed vertices with all consecutive edges, including wraparound. The script treats warnings as errors and prints axiom dependencies. The checked results use only `propext`, `Classical.choice` and `Quot.sound`.

See [the validation record](Validation.md) for the original runs, small SAT checks and reproducibility details. The evidence for orders 18 through 34 still relies on external computations. The Lean proof does not execute the C++ program. Its mathematical assumptions are explicit in the statements.
