# Pentagons force a single power-of-two cycle

**Theorem.** A nonempty finite simple cubic graph with a spanning collection of vertex-disjoint pentagons has a simple cycle whose length is a power of two. There is no order bound and no embedding hypothesis.

The statement and proof are kernel checked in `Erdos64.Pentagonal.cubic_pentagons` in [PentagonFactor.lean](PentagonFactor.lean). A bijection $Q\times\mathbb Z/5\mathbb Z\to V$ labels the vertices by a pentagon and their cyclic position on it. The hypotheses say each consecutive pair in a pentagon is adjacent, $Q$ is finite and nonempty, and every vertex has degree three. The conclusion is the single-cycle conclusion of Erdős #64.

**Context.** [The December MathLab manuscript, §9](https://hexagonmath.org/pdf/2612.01080v1#page=21) proves a pentagon truncation result assuming two suitably intersecting faces. Here arbitrary rotations are allowed. Its Corollary 9.5 also gives an immediate written consequence of our theorem. Every finite vertex-transitive cubic graph of girth five has a power-of-two cycle. Indeed, if it avoids lengths 4 and 8, Corollary 9.5 supplies the pentagon factor. This external corollary is not needed in Lean. No priority claim is made.

## From pentagons to a routing problem

Assume there is no power-of-two cycle. A chord in any pentagon would give a 4-cycle. Thus the third edges form an external matching. Contract the pentagons. In a cycle through different contracted vertices we have two choices of arc inside each pentagon. Include the incoming matching edge in the local length.

| Turn | Distance between the two matching endpoints | Costs |
|---|---:|---|
| A | 1 | 2 or 5 |
| B | 2 | 3 or 4 |

Parallel links would give a cycle of length 4 for two A turns, or 8 for either other combination. The quotient is therefore simple. Incoming and outgoing ports are always distinct on a cycle. The chosen paths lie in disjoint pentagons, so the resulting cycle is simple.

If a quotient cycle has length $n$ and $y$ turns of type B, its possible lengths in the original graph are

$$2n+y+3a+b,\qquad 0\le a\le n-y,\quad 0\le b\le y.$$

Every 4-cycle of the quotient lifts to a power of two. In order of increasing $y=0,1,2,3,4$ one can use lengths $8,16,16,16,16$. In particular the quotient has no 4-cycle.

## Prescribing one B turn in four

Start along any quotient edge. Prescribe the successive turns by the repeating word **AAAB**. From any entrance there are exactly two possible exits of the prescribed type. Choose one that would not close a cycle of length 3 or 5 with the current simple path. Indeed the only two problematic earlier vertices would be two and four edges behind the current vertex. If both were adjacent to it, those two edges and the two intervening path edges would give a 4-cycle.

On first revisiting a vertex, the intervening segment is a simple cycle of length $n\ge4$, $n\ne5$. Its final turn, at the repeated vertex, need not have the prescribed type. The other $n-1$ turns form a contiguous part of the periodic word. Hence

$$n-4\le4y\le n+6.$$

For $n\ge9$ we have $y\ge2$, so the attainable lengths form the full interval $[2n+y,5n-y]$. Indeed consecutive choices of $a$ translate an interval of $y+1$ integers by three. We also have $3y\le n+2$ by the upper bound and integrality. The least power of two at least $2n+y$ is at most $2(2n+y)-2$ and hence at most $5n-y$.

The small cases left are $n=6,7,8$ with $y=1,2,3$. The following pairs $(a,b)$ give the required power.

| $n$ | $y=1$ | $y=2$ | $y=3$ |
|---|---|---|---|
| 6 | (1,0) | (0,2) | (0,1) |
| 7 | (0,1) | (0,0) | (4,3) |
| 8 | (5,0) | (4,2) | (4,1) |

Thus the first repeat always yields a power-of-two cycle. A path without a repeat cannot continue indefinitely in the finite quotient.

## Lean proof and scope

[Pentagonal.lean](Pentagonal.lean) proves the numerical lemma, the extension argument and the construction of a simple cycle from the local paths. `Scheme` allows more general blocks with both prescribed sets of path lengths available and a choice of exit avoiding any one specified neighbour. [PentagonFactor.lean](PentagonFactor.lean) verifies those hypotheses from actual pentagons, deals with parallel links and proves the cubic theorem. It also proves the version for a pentagon factor with an external matching embedded as a subgraph.

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-pentagons.sh` here with the pinned Lean and Mathlib v4.19.0. This builds the files from scratch, including the shared lemma in [WalkCollisions.lean](WalkCollisions.lean) which closes a walk with distinct tail vertices into a cycle. The [seven axiom reports](Pentagonal.log) use only standard Lean axioms. No search over graph orders enters the proof.

This theorem does not show that arbitrary graphs of minimum degree three contain these blocks. The [short-cycle packing theorem](Walks.md) supplies neither a spanning factor nor the required lengths.
