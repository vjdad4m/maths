# A breadth-first bound for claw-free cubic graphs

**Theorem.** A nonempty finite simple claw-free cubic graph with no power-of-two cycle has at least **1,020 vertices**. The argument below gives a lower bound of **340** on the order of the associated cubic graph avoiding every cycle length $m$ with a power of two in $[2m,3m]$.

This is a written proof. [Lean](ClawFree.lean) checks the short lengths, the obstruction to a ring of pentagons of arbitrary size, the binary prefix argument and both conditional layer inequalities. The graph arguments supplying their hypotheses are not formalized. [A local Python audit](audit_claw.py) separately checks the short chord patterns. The proof uses no enumeration of cubic graphs.

The triangle expansion and the earlier bound of 114 are from [Nowbandegani, Esfandiari, Haghighi and Bibak, Proposition 6, Corollary 7 and Theorem 9](https://doi.org/10.7151/dmgt.1732). A [December 2026 preprint](https://isitsolved.com/journal/2612.00779) reports a computational bound of 612. No priority claim is made here. All cycles are simple and may have chords.

## 1. Contraction and the permitted lengths

Choose a connected component of a putative counterexample. Every vertex belongs to a triangle because its three neighbours cannot be independent. Two triangles meeting at a vertex would share an edge by cubicity, producing a 4-cycle. Thus the triangles partition the vertices. Contract them to obtain a connected cubic graph $H$. There is no loop, and two edges between the same two triangles would give a 4-cycle in the original graph.

Every $m$-cycle in $H$ lifts to cycles of every length from $2m$ through $3m$ by using one or two edges inside each visited triangle. Call a length **permitted** if its interval contains no power of two. In particular, the only permitted lengths from 3 through 16 are
$$
5,\qquad 9,\qquad 10.
$$

Every permitted length lies strictly between $2^j$ and $4\cdot2^j/3$ for some integer $j\ge2$. Indeed, if $2^j<m\le2^{j+1}$, the only power that can lie in $[2m,3m]$ is $2^{j+2}$. The case $m=3$ is excluded directly. Permitted lengths in different such intervals differ by at least four. The first possible jump is from 5 to 9, and the gap grows thereafter.

In $H$, every even edge set is a disjoint union of cycles, since every selected degree is zero or two. In particular **no nonempty even edge set of size at most 16 has size divisible by four**. Every such size would be a sum of 5s, 9s and 10s, which misses 4, 8, 12 and 16. The observation applies to symmetric differences even when they are disconnected.

## 2. Intersections of short fundamental cycles

In a rooted tree, a non-tree edge with both ends in the tree determines its fundamental cycle, consisting of the edge and the tree path joining its ends. Its top vertex is the lowest common ancestor of its ends. A pair of different fundamental cycles meets, if at all, in a tree path, because each cycle has exactly the vertices of its tree path and their extra edges are distinct. A meeting at only one vertex is impossible in a cubic graph. If the common path has $i$ edges then their symmetric difference is a single cycle of length the sum of their lengths minus $2i$.

Fix a top vertex and two different child branches. Count the fundamental 9-cycles and 10-cycles running between this pair by $q$ and $t$. These cycles all share the first two tree edges, one in each branch. The following bounds hold.
$$
q\le2,\qquad t\le2,\qquad q=2\ \Longrightarrow\ t=0. \tag{2}
$$

* Two 9-cycles must share exactly four edges, since $18-2i$ is even and at most 16 as soon as $i\ge1$. Two 10-cycles using the same two child branches must share exactly five, since $20-2i\le16$ for $i\ge2$.
* Three cycles of the same length would therefore have constant pairwise intersection size. In either branch consider the three pairwise common prefix lengths of their paths down from the top vertex. Their minimum is attained at least twice, as the two shorter common prefixes of three paths agree. The two triples of lengths add coordinatewise to a constant. Hence the maximum in either triple is attained at least twice too, forcing all three values to be equal. At the end of the common prefix in that branch there must then be three distinct continuations. A path ending there uses its own non-tree edge as continuation. The incoming tree edge leaves room for only two continuations. For the Lean lemma `no_constant_overlap`, encode each successive choice after the first child by one bit, including the final non-tree edge. The first differing bit in each branch counts the shared edges there minus one. Bits after the path ends can be chosen arbitrarily.
* Suppose two 9-cycles and a 10-cycle use this pair. Let the 10-cycle overlap the two others in $a,b$ edges. Each is 5 or 7, since $19-2i$ must be permitted for $i\ge2$. The two 9-cycles meet in four edges. If $u$ edges belong to all three cycles, then $u\le4$. The symmetric difference has size
$$
28-2(4+a+b)+4u.
$$
This is divisible by four and at most 16. It is nonzero since each non-tree edge occurs once. This contradicts the even-set observation.

In particular
$$
2q+t\le4,\qquad 6q+4t\le14. \tag{3}
$$

A non-root vertex has at most two children, so (2) and (3) apply there without specifying the branches. At a root with three children, there are at most six fundamental 10-cycles by summing over the three branch pairs. In a breadth-first tree there are at most **two** fundamental 9-cycles at that root. To see the latter, each such extra edge joins two depth-four vertices. Cycles using different branch pairs share only one branch. The required overlap of four forces their endpoints in that branch to coincide. If two cycles use the same pair and a third uses another pair then the first two share all four edges in one branch and at least one in the other, a contradiction. If all three pairs occur, the three extra edges form a triangle. This proves the root bounds.

## 3. No pentagon

First suppose $H$ has no 5-cycle. Root a breadth-first tree at any vertex. Let $n_i$ count vertices in layer $i$, $h_i$ count edges within it and $b_i$ count extra edges to the preceding layer, beyond the chosen parent edges. For $i\ge1$, counting degrees gives
$$
n_{i+1}=2n_i-b_i-2h_i-b_{i+1}. \tag{4}
$$
Through layer eight, a horizontal edge in layer $i\le7$ gives an odd fundamental cycle of length at most 15, necessarily 9. An extra edge from layer $i$ to $i+1$ for $i\le7$ gives an even fundamental cycle of length at most 16, necessarily 10. In either case the top vertex is in layer $i-4$. Consequently $n_0,\ldots,n_4$ are $1,3,6,12,24$, and the root bounds give $n_5\ge48-4-6=38$.

For $i=5,6,7$ we have $2h_i+b_{i+1}\le4n_{i-4}$ by (3). Also $b_5\le6$, $b_6\le2n_1=6$ and $b_7\le2n_2=12$ by (2). Thus $n_6\ge58$, $n_7\ge86$, $n_8\ge112$. Summing layers zero through eight gives at least $46+38+58+86+112=340$ vertices.

## 4. Choosing a pentagon

Suppose now that $H$ has pentagons. Distinct pentagons are vertex-disjoint. Otherwise they share an edge by cubicity and their symmetric difference has positive even size at most eight, which is impossible.

Form a graph on the pentagons, with one edge for each edge of $H$ directly joining different pentagons. This graph is a forest, including the exclusion of parallel edges. Indeed, take a ring of $r\ge2$ distinct pentagons, using two distinct links if $r=2$. In each pentagon the two ports are distinct by cubicity. The shorter turn has length 1 or 2 and the longer has length 4 or 3, respectively. Using all short turns gives a cycle in $H$ of length at most $3r$. Using all long turns gives one of length at least $4r$. Changing the turns one by one increases the length at each step by 1 or 3. The length ratio from first to last is at least $4/3$, too large for a single permitted interval. No step can cross between different permitted intervals either. This proves the assertion. The Lean lemma `ring` uses the least power of two at least twice the initial length. It stays strictly above three times every length by induction on the turns, contradicting the final length.

Take a pentagon $P$ of degree at most one in this forest. Use distance from $P$ for the layers, and choose one parent edge at each positive layer. The five vertices of $P$ are the roots of five trees. They each have one edge leaving $P$, since a chord would give a triangle. Formula (4) still holds at positive layers.

## 5. Edges between the five trees

An edge joining different trees forms, with its two paths to the roots, a path of length $l$ outside $P$ between two different vertices of $P$. If their shorter distance on $P$ is $a\in\{1,2\}$, both $l+a$ and $l+5-a$ must be permitted. For $2\le l\le14$, the only possibility is
$$
l=7,\qquad a=2.
$$
This follows by checking 5, 9 and 10 as the only short lengths. The two endpoint depths differ by at most one, so the exceptional edge joins two vertices of layer three. Call it a link and let $e$ denote the number of these links. Each link gives a 9-cycle using the shorter arc of $P$ and a 10-cycle using the longer arc.

Here are the incidence restrictions needed for the count.

1. The root pairs used by links form a matching when duplicates are ignored. Two different pairs sharing a root use opposite two-edge arcs of $P$ from that root. Their 9-cycles therefore intersect only on the common tree arm, in one to three edges. Their symmetric difference would be a single even cycle of length 12, 14 or 16.
2. Links between the same pair of roots have 9-cycles sharing two edges of $P$ plus at least one edge on each arm. The intersection is a single path. Its length must be four, so both arms diverge immediately after their first edge. Each pair of roots supports at most two links. Consequently the links use at least $e$ vertices of layer one, exactly $2e$ distinct vertices of layer two, and exactly $2e$ distinct endpoints of layer three.
3. No fundamental pentagon within a tree can meet a link arm. If it did, it would meet the associated 9-cycle and 10-cycle in the same tree segment. This segment has length at least one by cubicity and at most two since the tree has just one edge at its root and the arm ends at depth three. Its symmetric difference with the 10-cycle would be a single cycle of length 11 or 13. Likewise, a fundamental 9-cycle cannot be rooted at a vertex on an arm in layer one or two. Such a cycle and the link's 9-cycle would meet in a segment of length one or two, contrary to the required overlap of four.

## 6. Counting the layers from the pentagon

Write $p_i,q_i,t_i$ for the numbers of fundamental 5-, 9- and 10-cycles within individual trees with top in layer $i$. There is no such cycle with top in $P$, since each root has only one child. Each pentagon with top in layer one is directly adjacent to $P$, so $p_1\le1$.

The only extra edges between different trees affecting (4) through the computation of layer seven are the $e$ links. Within a tree, a fundamental pentagon with top in layer $i$ uses a horizontal edge in layer $i+2$, a 9-cycle uses one in layer $i+4$, and a 10-cycle uses an edge from layer $i+4$ to $i+5$. No other lengths are possible at these depths. This gives
$$
(n_0,n_1,n_2,n_3)=(5,5,10,20)
$$
and
$$
\begin{aligned}
n_4 &=40-2(p_1+e),\\
n_5 &=2n_4-2p_2,\\
n_6 &=2n_5-2p_3-2q_1-t_1,\\
n_7 &=2n_6-t_1-2p_4-2q_2-t_2.
\end{aligned}
$$

Each fundamental pentagon uses two vertices in each of the two layers immediately after its top. Distinct pentagons are disjoint, and the link arms in layers two and three are unavailable to them. Therefore
$$
2(p_1+e)+p_2\le10,\quad
2(p_1+e)+2p_2+p_3\le20,\quad
2p_2+2p_3+p_4\le n_4.
$$

By (3) the five first-layer vertices contribute at most $5\cdot14$ to $6q_1+4t_1$. At least $e$ of them are on link arms, so they contribute at most eight each by (2) and restriction 3. For the ten vertices of layer two, we similarly save two on each of the $2e$ affected vertices. Thus
$$
6q_1+4t_1\le70-6e,\qquad 2q_2+t_2\le40-4e.
$$

Substitution gives
$$
\begin{aligned}
|V(H)|&\ge40+n_4+n_5+n_6+n_7\\
&\ge -70+13n_4-10p_2-2p_3+10e\\
&\ge410-22(p_1+e)-6p_2+10e\\
&\ge350-10p_1\ge340.
\end{aligned}
$$
Each vertex of $H$ came from three vertices. The original component has at least $3\cdot340=1,020$ vertices.

## Reproduction and limits

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-claw.sh` with the pinned toolchain. [The log](ClawFree.log) records the arithmetic checks and the audit. The latter examines pairs and triples of non-tree edges between two child branches, and triples of horizontal edges between three root branches. It checks degree constraints and necessary cycle lengths, allowing a disconnected even edge set for the final three-edge symmetric difference. A surviving triple is only a local pattern.

Neither these checks nor the written proof cover arbitrary cubic graphs. Claw-freeness is used at the triangle partition, before the layer count.
