# A power of two as a sum of disjoint cycle lengths

Every nonempty finite simple graph of minimum degree at least three has a **nonempty family of pairwise edge-disjoint simple cycles whose total length is a power of two**. In a cubic graph the cycles are vertex-disjoint. The argument gives no bound of one on the number of cycles. For example, lengths 3 and 5 add to 8. This arithmetic example illustrates the gap in using such a family to answer [Erdős #64](https://www.erdosproblems.com/64).

[The Lean theorem](CubicPacking.lean) covers the connected cubic case, stated as a power-of-two-sized edge set with degrees zero or two. The proof for general minimum degree below includes a separate, informal reduction to a block. No claim of priority is made.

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

## General minimum degree, on paper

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

## Why a single cycle needs more information

Consider a triangle $(3,6,7)$, a disjoint pentagon $(2,4,8,9,5)$ and three linking paths $(2,0,1,3)$, $(4,6)$ and $(5,7)$. This graph $H$ has 10 vertices, 13 edges and $U(H)=10$. It satisfies (1) with $p=4$, and the two rims have total length eight.

Every other cycle uses exactly two linking paths. If one is the long path then the lengths are in
$$
4+\{1,2\}+\{1,4\}=\{6,7,9,10\}.
$$
With the two short paths they are in $2+\{1,2\}+\{2,3\}=\{5,6,7\}$. Thus $H$ has no power-of-two cycle, even though (1) holds.

Such an $H$ really can occur in the connected cubic construction. Add adjacent vertices $x,y$ and join $x$ to 0 and 1 and $y$ to 8 and 9. This gives a connected simple cubic graph with $s=6$, $p=4$, and deleting the connected set $\{x,y\}$ recovers $H$. The original cubic graph has the 8-cycle $(0,1,3,6,4,8,y,x)$. The example rules out deriving a single cycle in the remaining graph from (1) alone. It leaves open arguments using the deleted vertices or a different choice of them.

## Verification

With the matching Lean and Mathlib v4.19.0 toolchain, run

```sh
MATHLIB=/absolute/path/to/mathlib4 ./check-packing.sh
```

The [independent audit](audit_packing.py) enumerates eligible labelled blocks of orders four through six and checks every maximal deletion set above. It counts edge sets by size and boundary parity with an include-or-omit recurrence, checking the multiplicity bound with the actual dimension of each remaining cycle space. It is a small test of the graph argument, separate from the formal proof. The counts are 1, 86 and 5,218 blocks, with 1, 131 and 9,073 maximal sets respectively. The [validation log](Packing.log) also records the axiom reports.
