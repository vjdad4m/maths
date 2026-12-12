# Erdős #64 · Power-of-two cycles

[Erdős–Gyárfás](https://www.erdosproblems.com/64) asks whether every nonempty finite simple graph with minimum degree at least three contains a simple cycle of length $2^k$ for some $k\ge2$. This remains open here. A *power-free* graph avoids all those lengths. All cycles below allow chords.

**Result and limits.** A conditional Lean proof gives at least **136 vertices** for any power-free **cubic bipartite** graph, assuming a finite exclusion through 32. There is no connectivity assumption on the cubic bipartite graph. An independent exhaustive C++ computation supports that exclusion. The enumeration remains outside the Lean kernel. No SAT proof or independently checked UNSAT certificate is supplied. No priority claim is made.

## What the search tests

For every even $n$ from 4 through 32, take **connected** simple graphs on $n$ vertices having **exactly two degree-two vertices**, with every other vertex of degree three. There are $3n/2-1$ edges. The auxiliary graphs need not be bipartite or biconnected. The degree sum forces even order, and no smaller simple graph has these degrees.

The search excludes only lengths **4, 8 and 16**, including at order 32. This enlarges the set of possible survivors. A zero count therefore rules out every power-free example in the stated class. A positive count would require checking longer powers too. With all three lengths prohibited, the [recorded run](results-32.txt) found zero completions in 589,277,082 states. Counts refer to branches, which can include isomorphic copies.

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

## Reduction by counting preimages of Hamming balls

The suppression argument builds on [MathLab, §6, Lemma 6.1 and Theorem 6.2](https://hexagonmath.org/pdf/2612.01080v1#page=10). That source reports a biconnected search through 24, and gives 100 or 108 depending on the other computational inputs. An earlier argument used the [Ducoffe–Dumitru cubic search through 48](https://arxiv.org/abs/2609.28594) in the singular case. For 136, that argument needs the cubic exclusion only through order 44, since $\lfloor 2\cdot67/3\rfloor=44$. The argument below removes this dependency entirely.

Write $t=34$ and assume the connected exclusion through $t-2$. Let $M$ be the binary biadjacency matrix of a power-free cubic bipartite graph. The two parts have equal size $m$ by counting incidences. For any nonzero column indicator $x$, retain the incidences from its support. A row with odd sum contributes a 1 to $Mx$. If there are at most two odd rows, discard one selected incidence at each. Each remaining row has zero or two selected entries. Replace each pair by an edge on the support. The result is simple because a repeated pair would be a 4-cycle. Each simple cycle lifts to one of twice its length using distinct rows as intermediate vertices. Thus the suppressed graph is power-free.

* If $|Mx|=0$ or 2, the support has even size by parity of the column weights. Suppression yields a cubic graph or a graph of total deficit two, including a possible leaf. The preceding reduction forces $|x|\ge t$.
* If $Mx=e_i$, choose a selected column incident to row $i$ and remove it. The remaining support has syndrome of weight two, so $|x|\ge t+1$.

For each binary $y$ of length $m$, put $S_y=\{x: |Mx+y|\le1\}$. Each $x$ lies in exactly $m+1$ lists, so the mean list size is $m+1$. Distinct words in any list differ in at least $t$ places by the preceding argument. In a list of size $q$, each coordinate contributes $w(q-w)\le q^2/4$ to the sum of unordered distances. Hence
$$2t q(q-1)\le m q^2.$$
If $0<m<2t$ and $q\ge m+1$, cancellation gives $(2t-m)q\le2t$. Using $q\ge m+1$ forces $m=2t-1$, $q=2t$ and equality throughout. No list can be larger than average, so **all lists have size 68** and all distinct pairs have distance 34.

For any attained $y$, fix a preimage. A word in $S_y$ with a different image would have a unit syndrome difference and hence distance at least 35 from this preimage. Thus every nonempty fibre has size 68, impossible since $68$ does not divide $2^{67}$. This proves $m\ge68$ without assuming that $M$ is invertible. The same argument works for even $t$ with $2t\nmid 2^{2t-1}$.

## Independent sets without minimality

In an arbitrary cubic power-free graph on $2a+d$ vertices, take an independent set of size $a$ as columns and the remaining $a+d$ vertices as rows. Each column still has weight three and each row has weight at most three. Edges between rows do not affect suppression. The same count gives a list of size at least $k=\lfloor(a+d)/2^d\rfloor+1$. Choosing exactly $k$ words and rounding the contribution of each coordinate **before** summing gives the necessary inequality
$$t k(k-1)\le 2a\lfloor k^2/4\rfloor.$$
Under the same exclusion through 32, the following bounds hold for every power-free cubic graph in the indicated ranges, without any minimum-order assumption.

| Order $n$ | Independence number |
|---|---|
| $6\le n\le130$ | $\alpha\le n/2-2$ |
| $28\le n\le104$ | $\alpha\le n/2-3$ |

For example, $a=64,d=2$ gives $k=17$, requiring $9248\le9216$. A larger independent set would contain a subset of the forbidden size. [Rectangular.lean](Rectangular.lean) proves the inequality and checks the ranges with kernel reduction.

## Reproduction

Use a C++17 compiler with OpenMP and Python 3.10 or later. The search defaults to four threads. Results are deterministic across thread counts.

```sh
cd erdos-64
OMP_NUM_THREADS=4 ./replay.sh 32
```

The formal part uses Lean and Mathlib **v4.19.0**. With a built checkout of this Mathlib release and its dependencies, run the following in the same directory.

```sh
MATHLIB=/absolute/path/to/mathlib4 ./check-lean.sh
```

[BinaryReduction.lean](BinaryReduction.lean) includes the original two-hypothesis route and the stronger one-hypothesis theorem `ordinary_bipartite_136`. [Connected.lean](Connected.lean) proves that the connected search covers the total-deficit hypothesis and gives the end-to-end implication `connected_bipartite_136` from `ConnectedSearch 32`. [Labelled.lean](Labelled.lean) reduces this further to `LabelledSearch 32` on Boolean adjacency matrices with the two defects at labels 0 and 1. The final theorem is `labelled_bipartite_136`. The formal cycle predicate is an injection of cyclically indexed vertices with all consecutive edges, including wraparound. The script treats warnings as errors and prints axiom dependencies. The checked results use only `propext`, `Classical.choice` and `Quot.sound`.

The finite exclusion still relies on the implementation, compiler and execution. The Lean proof does not execute the C++ program. Its mathematical assumptions are explicit in the statements.
