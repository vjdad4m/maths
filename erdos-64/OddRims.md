# Simple cycles through isolated and frequent odd rims

This is a written extension of [PathBlocks](PathBlocks.md) to graphs with short cycles. The lift from a sequence of local choices to a **single vertex-simple cycle** and the final part of the stopping argument have separate [Lean proofs](OddRims.lean). The distribution on paths and its iteration are on paper.

## 1. Two concrete cases

Let $H$ be a finite nonempty simple graph of minimum degree at least three, maximum degree at most five and girth greater than 2048. Mark some vertices of odd degree. At each marked vertex of degree $q$, replace the vertex by a $q$-cycle, attaching its $q$ edges at distinct ports in any cyclic order. Leave all other vertices unchanged. Denote the result by $G$.

**Either of the following hypotheses suffices for $G$ to have a simple cycle of power-of-two length.**

* Distinct marked vertices are more than 80 edges apart in $H$. This includes an arbitrary number of isolated pentagons.
* Every simple path in $H$ on nine vertices meets a mark.

Triangles and pentagons may occur together. Unmarked vertices need not be cubic. The girth hypothesis is on the contracted graph. No girth bound is imposed on $G$.

## 2. Ports and the common starting point

A turn uses two distinct incident edges in the contracted graph. Every such turn is allowed. For ports $i,j$ on an odd rim of length $q$, put $b=\min(|i-j|,q-|i-j|)$. Then the two routes inside the rim have lengths $b,q-b$. Including the incoming link gives the following table.

| Vertex | Port relation | Available costs | Difference |
|---|---|---|---|
| Unmarked | any distinct edges | 1 | 0 |
| Triangle | distinct | 2, 3 | 1 |
| Pentagon | adjacent | 2, 5 | 3 |
| Pentagon | distance two | 3, 4 | 1 |
| Odd rim | distance $b$ | $1+b,1+q-b$ | $q-2b$ |

We construct reversible distributions on simple paths in $H$. The target cost per initial path is $R=1024$. Its number of edges can vary. We need a lift of a **simple cycle of paths**, so the two ports used at a join are always distinct. The simple cycle uses a vertex of $H$ only once. The internal arcs chosen there therefore have disjoint vertex sets from those in every other visited room.

In Lean, `Rim.rim` constructs both walks from an indexed cyclic listing with adjacent successive vertices and distinct positions before wraparound. The input edge is appended to the beginning of each arc. For an unmarked vertex a single incoming edge suffices for both choices. Write $B$ for the sum of the smaller costs and $W$ for the sum of the differences, called gaps. If the largest gap is at most one more than the number of unit gaps, every integer in $[B,B+W]$ is attainable. Indeed take unit gaps first, then each later shift overlaps or touches the interval filled so far.

The proofs `Rim.fill` and `Rim.lift_cycle` produce the subset of visits taking the longer route and concatenate the corresponding walks. They require distinct room labels and common endpoints for the two choices at each turn. Each local walk after dropping its first vertex has no repetition and lies entirely in the specified room. Thus the concatenation has no repetition after dropping its first vertex. When the endpoints agree and the length is at least three, the result has `SimpleGraph.Walk.IsCycle`. This condition is crucial. Repeated occurrences of the same contracted vertex would not suffice.

## 3. Isolated rims

Use only **unmarked** vertices as endpoints. From each such $x$ sample a uniform nonbacktracking walk in $H$ with first edge uniform. Let $C_0=0$. At step $i$ add the cost of leaving the current vertex, consisting of one edge plus the shorter internal arc if it is marked. There is no internal cost at the start. Thus $C_j$ counts $j$ edges and all internal costs at positions $1,\ldots,j-1$. Stop when $C_j=R$ at an unmarked vertex. Discard the proposal if no such position occurs.

Every increment is between 1 and 3. A success has at most $R$ edges and at least $R/3$ edges. Every successful path is simple by the girth of $H$. Its reverse has exactly the same cost because the endpoints are unmarked and internal distances are symmetric. Starting with mass $\deg_H(x)$, a particular successful path has unnormalized weight

$$\prod_{i=1}^{j-1}\frac1{\deg_H(x_i)-1}.$$

This proves mass reversal. An arbitrary cyclic joining of successful paths that is simple in $H$ lifts by always using the shorter arcs, contributing exactly $R$ per path.

**Loss estimate.** Stop first at the first index with $C_j\ge R-40$. This is determined by the prefix up to $x_j$, prior to the next turn. We have $C_j\le R-38$. The radius-40 ball there has at most one mark. Over the next 40 steps the walk is simple. If the proposal fails, a mark must occur at an arrival cost between $R-2$ and $R$. Otherwise the target is attained by an unmarked step. Up to that mark the costs from $x_j$ are unit costs, since there is no earlier mark in this part. Its position is at least 36 steps away. This deterministic implication is `Rim.rare_stop`.

Conditioned on the prefix, the potential target mark is fixed. There is at most one nonbacktracking route of length at most 40 to it, since two different routes would contain a short cycle. Every specified edge costs a factor at most $1/2$. Thus the discarded mass at each start is at most $2^{-36}$. This proof tolerates a marked vertex immediately beside the start. It only needs the separation hypothesis near the end of the proposal.

## 4. Frequent rims

Now allow all vertices as endpoints. Give each vertex an interval of width $\ell_x$, equal to 1 if unmarked and $1+q/2$ if marked. Lay the intervals in order along a uniform nonbacktracking walk from $x$. Start at a uniform point of the first interval and move $R$ units to the right. Stop at the vertex whose interval contains that point. Use half-open intervals.

For a fixed path the probability of choosing its endpoint, conditional on following the path, is the overlap length of the first interval with the last shifted left by $R$, divided by the first width. Reflection shows that the overlap length is unchanged under reversal. Thus the path masses are reversible for starting mass $\deg_H(x)\ell_x$. Indeed the unnormalized path weight is the overlap length times the same interior product as in section 3.

The number $n$ of links satisfies $292\le n\le1024$, since each width lies in $[1,7/2]$ and positive overlap requires $R<(n+1)7/2$ and $n-1<R$. Among the first 288 internal vertices there are at least 32 marks, by splitting them into groups of nine. At a marked vertex, conditioned on the past up to arrival, the probability of a unit gap is one for a triangle and $2/4$ for a pentagon. At a pentagon these are the two nonadjacent exits out of four. Do not condition on the sampled final endpoint when using this estimate.

Discard a path if it has fewer than two unit gaps among **all** internal turns. This is invariant under reversal. Its probability is bounded by the chance of at most one success in 32 independent fair trials, $33/2^{32}<10^{-7}$. To justify the comparison, use a fresh uniform random number at each successive marked turn with the first half assigned to unit gaps. The first 32 such turns occur before any possible stop.

For a simple cyclic concatenation of $N$ retained paths, let $d_i$ be the distance between the centers of the endpoint intervals in path $i$. Positive overlap gives $|d_i-R|<7/2$. Each internal width occurs once, and the two half widths at each join give its full width. This is exactly the midpoint of the two turn costs. Consequently

$$\sum_i d_i=B+W/2,\qquad |2RN-(2B+W)|<7N,\qquad W\ge32N.$$

Hence $RN$ lies between $B$ and $B+W$. The largest gap is at most three and there are at least two unit gaps. Section 2 now gives a single simple cycle of length $RN$. This argument allows either choice at the final join. It does not assume that a pentagon has just three ports.

## 5. Why the path iteration applies

We give the details for both constructions to make clear the role of the anchor vertices at which paths start and end. The isolated case has no transition states at marked vertices. These vertices are still tested for collisions.

Use the notation of [PathBlocks](PathBlocks.md), initially $r=R$, $a=10$, $d=3$, $D=8$, $p=256$. Start with the unnormalized weights in section 3 or 4. At each anchor multiply its starting mass by its retention probability, then condition its law on retention. This leaves the weights of retained paths unchanged. There is at least one anchor by the hypotheses. The masses are at least $3(1-10^{-7})$ initially and stay above $3/2$ by the later loss budget. Before discarding, the first edge has uniform law. Its sum error increases by at most $2\cdot10^{-7}$ at initialization.

Paths of at most $R$ edges with the same starting vertex and different first edges cannot meet again, and there is at most one such simple path to any specified endpoint. These facts use the girth bound $2R$. The second error of PathBlocks vanishes initially. Every successful path has at least 292 links, so its conditional probability is at most $2\cdot2^{-291}$, safely below $2^{-256}$. First-edge classes have the actual degrees of the anchors, between three and five.

At each fixed initial offset the mass at $y$, before discarding, is bounded by $(7/2)\deg_H(y)\le35/2$. This follows by comparison with the unstopped walk started with mass $(7/2)\deg_H(x)$ at **all** vertices, which has stationary oriented edge weights. At later scales use the bound $2r(35/2)$ for the mass of **all occurrences** of $y$ within a stationary block. It holds initially by summing over offsets and propagates by stationarity and restriction to retained paths. The bound is valid at vertices which are never anchors.

Here is how to use these bounds in the proof of PathBlocks.

* At a block boundary the ratio of maximum to minimum anchor mass is at most $(35/2)/(3/2)<2D$. This suffices for the endpoint estimate (1).
* For a marked block of a free-start chain, fixing a vertex but summing over its positions costs at most $2r(35/2)/\min\pi\le2r\cdot2D$. Fix the first chain with its boundary condition and sum over at most $2r$ positions in its marked block. Thus in (2) and the discard estimates the factor $(2r)^2$ for comparisons of two blocks is unchanged. No uniformity at individual offsets is required after the first scale.
* Keep the ordered list of initial paths in each joined block. If a cyclic chain of $s$ blocks at scale $r$ is simple in $H$, it consists of $N=rs/R$ initial paths. Sections 3 and 4 lift it to a simple cycle in $G$ of length $RN=rs$, a power of two. Thus in a power-free graph the nonadjacent intersection used in the two-cut estimate must occur, regardless of the different numbers of links in $H$.
* The [numerical induction](PathBlocks.lean) includes the initial mode $(10,3,256)$. Thereafter $a\ge21$. Both errors stay below $10^{-5}$. Hence the proof would construct simple paths containing unboundedly many nonempty initial paths in the finite graph $H$, a contradiction.

## 6. Other bounded odd lengths

The same argument gives qualitative versions for any fixed upper bound $M\ge3$ on degrees in $H$. The following choices specify sufficient hypotheses. All marked degrees are odd. Fix $d\ge2$ with $2^d\ge M(1+M/2)$ and let $r=2^a$, $a\ge21$, be so large that

$$r/(1+M/2)>5a+4d+68.$$

Require girth greater than $2r$. The endpoint bound then holds for $p=5a+4d+65$. The mass ratio used in the cuts is at most $M(1+M/2)/(3/2)<2\cdot2^d$.

For the isolated case put $m=\lfloor(M-1)/2\rfloor$ and $T=2m+36$. Require $r>T$ and mutual distances greater than $2T$. Every increment is at most $m+1$. The last-window proof places the unique possible mark at least $T-2m=36$ steps from the start of that window.

For the frequent case fix any positive integer $b$ such that every simple path on $b$ vertices meets a mark. Choose $h\ge M+2$ large enough that among $h$ independent trials of success probability $2/(M-1)$ the probability of fewer than $M-3$ successes is below $10^{-7}$. Increase $a$ so that $r/(1+M/2)>bh+2$. At every odd rim there are two exits with unit gap. The first $h$ marked turns therefore suffice for the same loss estimate, discarding paths having fewer than $M-3$ unit gaps over the whole interior. The midpoint error after doubling is at most $M+2$ per path and each contributes at least $h$ units to the total gap. No gap exceeds $M-2$. The Lean theorem `Rim.band` checks the lift given the local walks, distinct labels, total midpoint identity, and the width and unit-gap bounds. Its midpoint inputs are multiplied by four.

## Verification and limits

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-blocks.sh` from `erdos-64/`. [The log](PathBlocks.log) includes the numerical induction, the two rim paths, the subset selection, the vertex-simple lift, the midpoint implication and the deterministic stopping lemma. The underlying graph sampling, probability estimates, high-girth initialization and iteration remain written arguments.

The two regimes leave a gap. For example, after very few marked visits a path can have only adjacent pentagon turns, with gaps all equal to three. Such turns alone do not fill an interval. Nearby marked vertices can also spoil the single-target estimate in the sparse construction. These are obstructions to the proofs, not counterexamples to Erdős #64.
