# Why a single projection can fail

[NearCut.md](NearCut.md) uses two projections. The following independent controls concern the simpler test using just one. None is a counterexample to Erdős–Gyárfás.

## Exact test in a cubic graph

Let $S$ be independent with at least two members. Each outside vertex with two contacts in $S$ can pair them. A vertex with one contact has to drop it. With three contacts it must drop at least one. Thus all but one branch can retain three contacts exactly when every row with an odd number of contacts touches the same exceptional branch $d\in S$. This allows the case with no odd rows.

Let $M$ be the binary adjacency matrix. Write $x$ for the indicator of $S$. A solution to the preceding test exists if and only if **some nonempty independent set has $Mx$ of weight zero or one**. A singleton has weight three. If an acceptable set has two or three odd rows, remove its exceptional branch. This toggles exactly its three neighbors, leaving at most one odd row. Conversely, for one odd row choose a selected neighbor to absorb its lost incidence.

## Controls and reproduction

[projection-cases.txt](projection-cases.txt) has 24 fixed graphs. Each row gives the order, number of acceptable sets, minimum such mask, number of nonempty independent sets of syndrome weight at most one, minimum such mask, then a perfect matching as a list of mates in vertex order. Add the matching to the cycle in numerical order with the wraparound edge. Bit $i$ denotes vertex $i$. An empty result uses 4294967295 as its minimum.

* The first 14 graphs avoid squares and 8-cycles, and each has a 16-cycle. Ten have no acceptable set.
* The last ten are square-free and have exactly one internal edge in each parity class of the numbered cycle. All ten have acceptable sets.

The [OpenCL kernel](projection.cl) tested all 40,315,650,048 possible masks across these graphs, rejecting adjacent selections early. For each graph set $N[i]$ to the 32-bit neighbor mask of vertex $i$. Initialize four unsigned outputs to 0, 4294967295, 0, 4294967295. Use the arguments $N$, output, start and order, with start taking multiples of $2^{24}$ below $2^n$. Launch $2^{24}$ work items per batch with local size 128, keeping the same outputs across batches. The four outputs match columns 2 through 5.

Run `python3 -B audit_projection.py` for a separate CPU check without OpenCL. It solves the binary systems with right-hand sides zero and each unit vector, tests independence, then checks all extensions by one vertex to recover the full set counts. It also verifies the cycle controls by a separate simple-path search. The script is part of `check-core.sh`. The test set is deliberately selected and gives no population estimate or exclusion by order.

## A near-bipartite negative control

The function `switched()` builds two parts of size 27. In each part use three groups indexed by $i=0,1,2$ with subscripts modulo nine. Join $A_{i,t}$ to $B_{j,t+h_{ij}}$, where

$$h=\begin{pmatrix}0&0&0\\0&1&3\\0&3&2\end{pmatrix}.$$

Remove the links joining $A_{0,0}$ to $B_{0,0}$ and $A_{1,4}$ to $B_{1,5}$. Join the two freed endpoints within each part. The graph is cubic with no 4- or 8-cycle. The CPU calculation finds four kernel vectors, all three nonzero ones having an internal edge in their support. No unit vector is in the image. Therefore the one-projection test fails even with one internal edge on each side.

Using $A_{2,t}$ as the nine branches, the second projection produces degrees $2,3,3,3,3,3,3,3,3$. A square there lifts to this 16-cycle, with the final edge returning to 18.

```
18 47 17 36 24 53 14 32 23 52 7 34 25 37 9 27
```

The numbering is $9i+t$ in $A$ and $27+9i+t$ in $B$. The script checks every edge and checks distinctness of all 16 vertices. The controls are executable evidence outside Lean.
