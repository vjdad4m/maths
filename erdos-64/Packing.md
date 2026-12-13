# A power of two as a sum of disjoint cycle lengths

Every nonempty finite simple graph of minimum degree at least three has a **nonempty family of pairwise edge-disjoint simple cycles whose total length is a power of two**. In a cubic graph the cycles are vertex-disjoint. The argument gives no bound of one on the number of cycles. For example, lengths 3 and 5 add to 8. This arithmetic example illustrates the gap in using such a family to answer [Erdős #64](https://www.erdosproblems.com/64).

[The full packing proof](SimplePacking.lean) works in Mathlib for every finite simple graph of minimum degree at least three. In fact one can prescribe any edge to avoid. The selected family may still contain several cycles. No claim of priority is made.

## A binary counting lemma

Write $p=2^k$. Let $C$ be a family of subsets of a finite ground set, containing the empty set and closed under symmetric difference. Suppose $|C|\ge 2^p$. There are an **even** number of members of $C$ whose cardinality is divisible by $p$. In particular, if every member has size less than $3p$, some member has size $p$ or $2p$.

To see this, work modulo two. For every $w\ge0$,
$$
\sum_{i=0}^{p-1}\binom wi \equiv [p\mid w].
$$
Indeed, $(1+X)^p=1+X^p$ over the binary field. Modulo $X^p$ we can therefore replace $(1+X)^w$ by $(1+X)^{w\bmod p}$. Summing the coefficients of the resulting polynomial gives $2^{w\bmod p}$, which is odd exactly when the remainder is zero.

Sum this identity over $w=|x|$ for $x\in C$. For each fixed subset $t$ of size less than $p$, there are fewer than $|C|$ possible intersections with $t$. Two distinct members with the same intersection have a nonempty symmetric difference $d\in C$ disjoint from $t$. The map $x\mapsto x\mathbin{\triangle} d$ pairs the members containing $t$ without fixed points. This makes every contribution on the left even. The empty set contributes one on the right, so some other member also contributes.

[Packing.lean](Packing.lean) proves the binomial identity by Pascal's recurrence and implements the pairing by splitting at one element of $d$. The strict cap $3p$ is sharp for arbitrary binary families. All unions of $p$ disjoint triples form a family of size $2^p$ with every weight divisible by three.

## A sufficient graph condition

For a nonempty graph $H$, write $e(H)$ and $v(H)$ for its numbers of edges and vertices. Set
$$
U(H)=\sum_{v\in V(H)} \left\lfloor\frac{d_H(v)}{2}\right\rfloor.
$$
It suffices to find a subgraph $H$ and a power of two $p$ satisfying
$$
e(H)-v(H)+1\ge p,\qquad U(H)<3p. \tag{1}
$$

The even edge sets of $H$ form a binary family. Their number is at least $2^{e(H)-v(H)+1}$ since the parity at any one vertex is determined by all the other parities. More explicitly, classify all edge sets by the other $v(H)-1$ parities. Taking symmetric differences with a representative injects each nonempty class into the family of even edge sets. Each even edge set has size at most $U(H)$ by summing degrees. The counting lemma now produces an even edge set of size $p$ or $2p$. Repeatedly remove a simple cycle from its nonempty edge set. This preserves even degrees and exhausts all edges. In a simple graph the total is at least four.

[Incidence.lean](Incidence.lean) proves the even edge set conclusion of (1). Its inputs are edge and vertex types and an incidence relation with precisely two distinct endpoints per edge. There is no assumption of connectivity.

## How many such edge sets are forced?

Let $p=2^k$. An affine binary family is closed under $x\mathbin{\triangle}y\mathbin{\triangle}z$ for any three of its members. An affine family of size at least $2^{p+d}$ containing one member whose size is divisible by $p$ contains **at least $2^{d+1}$ such members**, counting the empty set if present.

The same parity argument works on affine families. For each small $t$, translation by $x\mathbin{\triangle}y$ still preserves the family, even if the translation vector itself is absent. Thus any one qualifying word has a distinct qualifying partner. Choose a coordinate where these two differ. Their symmetric difference interchanges the two halves defined by this coordinate. Both halves are affine, have equal size, and still contain a qualifying word. Induction on $d$ proves the assertion. This is the binary polynomial minimum-weight argument applied here to the binomial identity. It is sharp even for linear families. Take all subsets of $p-1$ individual coordinates together with arbitrary unions of $d+1$ additional disjoint blocks of size $p$. Exactly the words using no individual coordinates qualify.

For a graph satisfying (1), put $d=e(H)-v(H)+1-p$. [The checked theorem](Incidence.lean) `incidence_count` yields at least
$$
2^{d+1}-1
$$
distinct even edge sets of size $p$ or $2p$. This counts edge sets, regardless of how many decompositions into cycles they admit. For instance, for any cubic graph of order 44 take $p=16$. The graph has 66 edges, $U=44<48$ and $d=7$. Thus it has at least **255** distinct unions of vertex-disjoint cycles of total length 16 or 32. The estimate still leaves the connectivity of each union open.

## Connected cubic graphs

Write $v(G)=2s$ and $e(G)=3s$. Choose the largest power of two $p\le s$. Delete a connected set of $s-p$ vertices, taking the empty set if $s=p$. Such a set can be grown one vertex at a time by connectedness. At most $2(s-p)+1$ edges are lost. The first deleted vertex costs three edges and every later vertex costs at most two new edges. The remaining graph $H$ has $s+p$ vertices, at least $s+2p-1$ edges, and
$$
U(H)\le s+p<3p.
$$
Thus (1) holds. Every selected degree is zero or two, so in a simple graph each nontrivial component is a cycle. The construction works for any such connected deletion set.

[CubicPacking.lean](CubicPacking.lean) proves `Erdos64.Packing.cubic` without any bounded search. Disconnected cubic graphs can be handled by choosing a connected component.

## Arbitrary minimum degree and prescribed deletions

Let $G$ be a finite simple graph of minimum degree at least three. Write $n=|V(G)|$, $m=|E(G)|$, $s=m-n$ and let $p$ be the largest power of two at most $s$. These are well defined since $2m\ge3n$ and $n>0$.

**Theorem.** Fix any vertex $x$ and any set $J$ of edges incident to $x$ with
$
|J|\le s-p+1.
$
There is a family of pairwise edge-disjoint simple cycles in $G$ avoiding $J$ and having total length $p$ or $2p$. In particular, **any one prescribed edge can be avoided**. If $d_G(x)\le s-p+1$ one may avoid the entire vertex. The allowance of one edge cannot always be increased to two. Removing two edges at a vertex of $K_4$ leaves just one triangle and a pendant edge.

This holds for disconnected graphs as well. [GeneralPacking.lean](GeneralPacking.lean) proves the even edge set statement for incidence relations. [SimplePacking.lean](SimplePacking.lean) transfers it to arbitrary finite vertex types and proves the simple-cycle assertion. The theorem names are `Erdos64.Packing.prescribed`, `dyadic_scale` and `avoid_edge`.

### Deleting whole stars and part of one more

Give vertex $v$ cost $c(v)=d_G(v)-2$. Write $c(S)=\sum_{v\in S} c(v)$ and let $T(S)$ consist of all edges touching at least one vertex in $S$. We have $c(V)=2s$.

We will delete a set $S$ of vertices and a subset $K$ of edges incident to a vertex $v\notin S$. With $r=s-p-c(S)$, arrange that
$
\begin{gathered}
0\le r<c(v),\qquad r\le |K|,\qquad J\subseteq T(S)\cup K,\\
|T(S)\cup K|\le |S|+c(S)+r+1. \tag{2}
\end{gathered}
$

* If $c(x)>s-p$, take $S=\varnothing$, $v=x$ and enlarge $J$ to a set $K$ of $s-p+1$ incident edges. There are enough edges since $d_G(x)=c(x)+2$.
* Otherwise take a set $S$ containing $x$ of maximum cardinality subject to $c(S)\le s-p$ and $|T(S)|\le |S|+c(S)+1$. The singleton $\{x\}$ qualifies and $S\ne V(G)$ since $c(V)=2s$. If $|T(S)|\le|S|+c(S)$ choose any $v\notin S$. In the equality case $|T(S)|=|S|+c(S)+1$ choose $v$ outside with a neighbour inside. Such an edge exists because otherwise $2|T(S)|=2|S|+c(S)$ by counting incidences, contradicting equality. Either way adding $v$ would preserve the inequality on touched edges. In the tight case at least one edge at $v$ has already been counted. By maximality $c(v)>r$. Take any $r$ edges at $v$ for $K$. Their possible overlap with $T(S)$ is harmless, and $J\subseteq T(S)$ already.

Let $H$ have the remaining vertices and edges. Since $v$ remains, it is nonempty. Inequality (2) gives
$
e(H)-v(H)+1\ge m-n-c(S)-r=p.
$
Each remaining vertex $w$ contributes at most $\lfloor d_G(w)/2\rfloor\le c(w)$ to $U(H)$. At $v$ we save at least $r$ more, because $d_H(v)\le c(v)+2-r$ and $c(v)-r\ge1$ imply
$
\left\lfloor d_H(v)/2\right\rfloor\le c(v)-r.
$
Thus $U(H)\le2s-c(S)-r=s+p<3p$, as required in (1). This avoids the need for any connectivity or block hypothesis.

### From even edges to Mathlib cycles

For a nonempty even edge set $X$, take any selected edge $ab$. Its endpoints remain connected by selected edges after deleting $ab$. Otherwise the vertices reachable from $a$ would define a cut crossed by exactly one selected edge, contradicting the even sum of selected degrees on that side. The Mathlib cycle lemma then puts $ab$ on a simple cycle in $X$. Removing that cycle preserves even degrees. Induction on the size of $X$ partitions it into simple cycles.

The formal `Piece G` stores a vertex $v$, a walk `G.Walk v v` and a proof of `IsCycle`. The theorem `decompose` verifies the disjointness, coverage and length sum. In `avoid_edge` the exponent is at least two because every simple cycle has length at least three and the sum is positive.

### A consequence for a single cycle

The **odd part** of a positive integer is what remains after dividing out all factors of two. Its divisibility preorder is expressed in Lean by
$
a\preceq b \quad\Longleftrightarrow\quad \exists j\ge0,\ a\mid b\,2^j.
$
If all the cycle lengths in a packing are pairwise comparable under this relation, one of them precedes all the others. It then precedes their sum, by taking a common exponent. A positive integer dividing a power of two is itself a power of two.

Consequently, for every allowed $J$, either there is a single power-of-two cycle avoiding $J$, or there are **two edge-disjoint cycles avoiding $J$ whose odd parts are incomparable under divisibility**. In the cubic case those cycles are vertex-disjoint. The theorem `alternative` gives this choice. In particular any counterexample must admit such a pair after removing each individual edge.

Following the [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) practice of checking the precise target, `Erdos64.power_or_separated` displays the [Formal Conjectures statement for #64](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/64.lean) as its first alternative under the original hypotheses. Its second alternative is `Separated G`. Eliminating that alternative in graphs without a power-of-two cycle is open. The proof uses the local Mathlib pin and makes no claim of external acceptance.

## Testing the gap

The [independent cycle audit](audit_general.py) contains a connected cubic graph on 24 vertices. A temporary version of the repository's induced-prefix search generated two-defect candidates without 4- or 8-cycles. Closing the defects by an edge yielded the displayed graph. The audit reads the explicit edges, so reproducing it requires no search generator.

Direct enumeration finds no 4- or 8-cycle and 207 simple 16-cycles. There are 342 pairs of vertex-disjoint cycles with incomparable odd parts and combined length 16. At least 88 such pairs avoid any specified vertex. Thus both alternatives can hold even when the small powers 4 and 8 have been excluded.

Now remove the path $2,6,12$ in that labelling, leaving 21 vertices, 29 edges, 16 vertices of degree three and five of degree two. This graph has $e-v+1=9$ and $U=21<24$, so (1) holds at $p=8$. It has no power-of-two cycle. Its packings of total length 8 or 16 are exactly the following.

| Cycle lengths | Packings |
|---|---:|
| 3, 5 | 5 |
| 3, 13 | 36 |
| 3, 3, 10 | 18 |

These 59 packings are all disconnected. Since degrees are at most three, they correspond one-to-one to even edge sets of those sizes. For every remaining edge there is even a two-cycle packing avoiding it. Thus the parity and edge-avoidance conclusions on a reduced graph can hold with no single power-of-two cycle there. Any proof using this reduction must exploit additional information, such as the edges back to the deleted vertices. The reduced graph lacks the original minimum degree.

## Earlier block argument

The following proof of the original packing assertion is retained for comparison and for the block audit. The formal proof above uses a direct argument.

First reduce to a two-connected subgraph $B$ in which all degrees are at least three apart from at most one vertex of degree two. Start in one connected component. If there is a cut vertex, retain it and just one component of its deletion, choosing a component that avoids any previous exceptional vertex. If that vertex is the cut vertex, either side works. Every retained vertex other than the cut vertex keeps all its neighbours and has degree at least three. Each step strictly reduces the order while retaining at least four vertices. In the final graph the possible exception has degree at least two by two-connectivity.

Write $s=e(B)-v(B)$ and let $p$ be the largest power of two at most $s$. Here $2s\ge v(B)-1$ and $s\ge2$. Assign each vertex the cost $c(v)=d_B(v)-2$. These costs sum to $2s$. Choose an inclusion-maximal connected vertex set $S$ of cost $c\le s-p$, allowing the empty set and requiring the exceptional degree-two vertex to be included if present. Its cost is zero, so this is feasible. Put $H=B-S$ and $r=s-p-c$.

For nonempty $S$, the number of lost edges is
$$
\sum_{v\in S}d_B(v)-e(B[S])\le c+|S|+1
$$
because $B[S]$ is connected. Consequently $e(H)-v(H)+1\ge s-c\ge p$. This inequality also holds for empty $S$. In particular $H$ has at least three vertices, since a simple graph on at most two vertices has $e-v+1\le1$.

Every remaining vertex has original degree at least three, so $\lfloor d_H(v)/2\rfloor\le c(v)$. If $S$ is nonempty, at least two distinct remaining vertices have a neighbour in $S$ by two-connectivity. Each such boundary vertex $v$ has $c(v)\ge r+1$ by maximality, and loses at least one incident edge. Hence
$$
c(v)-\left\lfloor\frac{d_H(v)}2\right\rfloor
\ge c(v)-\left\lfloor\frac{c(v)+1}2\right\rfloor
=\left\lfloor\frac{c(v)}2\right\rfloor.
$$
Two boundary vertices save at least $2\lfloor(r+1)/2\rfloor\ge r$, giving $U(H)\le 2s-c-r=s+p<3p$.

If $S$ is empty, every singleton costs at least $r+1$, so $B$ has minimum degree at least $r+3$ and at least $r+4$ vertices. Then $2s\ge(r+4)(r+1)>6r$ since $r^2-r+4>0$. As $r=s-p$, this implies $U(H)\le2s<3p$. This proves (1) in both cases.

In a putative counterexample, every resulting family has at least two cycles. Their lengths have no common odd prime factor, since any such factor would divide their sum. In particular at least two cycle lengths differ. These conclusions concern edge-disjoint cycles in general and vertex-disjoint cycles in the cubic case.

## A smaller example for the original count

Consider a triangle $(3,6,7)$, a disjoint pentagon $(2,4,8,9,5)$ and three linking paths $(2,0,1,3)$, $(4,6)$ and $(5,7)$. This graph $H$ has 10 vertices, 13 edges and $U(H)=10$. It satisfies (1) with $p=4$, and the two rims have total length eight.

Every other cycle uses exactly two linking paths. If one is the long path then the lengths are in
$$
4+\{1,2\}+\{1,4\}=\{6,7,9,10\}.
$$
With the two short paths they are in $2+\{1,2\}+\{2,3\}=\{5,6,7\}$. Thus $H$ has no power-of-two cycle, even though (1) holds.

Such an $H$ really can occur in the connected cubic construction. Add adjacent vertices $x,y$ and join $x$ to 0 and 1 and $y$ to 8 and 9. This gives a connected simple cubic graph with $s=6$, $p=4$, and deleting the connected set $\{x,y\}$ recovers $H$. The original cubic graph has the 8-cycle $(0,1,3,6,4,8,y,x)$. The example rules out deriving a single cycle in the remaining graph from (1) alone. It leaves open arguments using the deleted vertices or a different choice of them.

## Verification

With Lean and Mathlib v4.19.0, including the Mathlib modules `Combinatorics.SimpleGraph.Trails` and `Combinatorics.SimpleGraph.DegreeSum`, run

```sh
MATHLIB=/absolute/path/to/mathlib4 ./check-packing.sh
```

The [independent audit](audit_packing.py) enumerates eligible labelled blocks of orders four through six and checks every maximal deletion set above. It counts edge sets by size and boundary parity with an include-or-omit recurrence, checking the multiplicity bound with the actual dimension of each remaining cycle space. It is a small test of the graph argument, separate from the formal proof. The counts are 1, 86 and 5,218 blocks, with 1, 131 and 9,073 maximal sets respectively. The [validation log](Packing.log) also records the axiom reports.

[The direct cycle audit](audit_general.py) checks every labelled graph of minimum degree at least three on four, five and six vertices. It builds all unions of edge-disjoint simple cycles and checks every maximal allowed prescription at each vertex. This covers 1,885 graphs and 48,522 prescriptions, including repeated sets at different vertices. It also checks the two larger examples above. The Lean theorems do not depend on these tests.
