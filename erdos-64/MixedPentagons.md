# Cubic graphs covered by pentagons

**Theorem (written proof).** Suppose $G$ is a nonempty finite simple cubic graph and every vertex lies on a cycle of length five. Then $G$ has a simple cycle whose length is a power of two. Pentagons can overlap. Triangles are allowed.

[Pentagonal.md](Pentagonal.md) gives a separate, fully formalized proof for a pentagon factor. For the extension here, [MixedPentagons.lean](MixedPentagons.lean) checks the unbounded length calculation. The graph reduction and path argument below are written proofs. The short tables and local obstructions can also be reproduced with [audit_pentagons.py](audit_pentagons.py). The mixed theorem as a whole is **not** Lean-certified.

## 1. Components of the pentagon union

Assume no power-of-two cycle exists. In particular there is no 4- or 8-cycle. We use the three shapes of [Theorem 9.3 of the MathLab manuscript](https://hexagonmath.org/pdf/2612.01080v1#page=20). That theorem assumes triangle-freeness. The following argument explains why the same list works here.

A pentagon has no chord, since a chord gives a 4-cycle. Any two intersecting pentagons share an edge at each common vertex by cubicity. For distinct pentagons the intersection consists of paths of positive length. If there are at least two such paths, at most three edges of the second pentagon remain to connect them. Some connector is a single edge with both ends on the first pentagon, an impossible chord. Hence the intersection is a single path. Length one gives an 8-cycle by symmetric difference. Length three gives a 4-cycle from the two complementary two-edge paths, and length four forces equality. Only length two remains.

At most two pentagons contain a fixed two-edge path. One can extend the path at one end in at most two ways and the remaining common neighbour closing the pentagon is unique by 4-cycle exclusion. At most two pentagons contain a fixed edge as well. Each specifies one continuation at each end of the edge. Two distinct pairs of continuations must agree in one coordinate, so all pairs agree in a common coordinate. Otherwise two of the pentagons would share only that edge. The two-edge path bound now applies.

Consequently any pentagon meets at most two others. If it meets two, the shared two-edge paths are edge-disjoint and meet at a vertex. The other pentagons meet there too. The intersection graph therefore consists of isolated vertices, isolated edges and triangles. In the last case the three pairwise shared paths start at the common vertex, and any two lie in a pentagon and meet only at their common start. Their other ends form a triangle. Thus the components are as follows.

* **P** is a pentagon.
* **T** is a theta with branches of lengths $2,3,3$.
* **X** is a triangle with paths of length two from its three corners to a common centre, disjoint apart from the centre.

Call degree-two vertices of a component ports. The other vertices already have degree three. The internal paths between distinct ports have the following costs, **including one incoming link**. In T the port on the length-two branch is the middle port. The other four are side ports.

| Component | Port pair | Type | Costs |
|---|---|---|---|
| P | adjacent | A | 2, 5 |
| P | nonadjacent | B | 3, 4 |
| T | two ports on the same long branch | C | 2, 5, 6 |
| T | middle and side | U | 3, 4, 6, 7 |
| T | different long branches, near the same end | D | 3, 5, 6 |
| T | different long branches, near opposite ends | E | 4, 5, 7 |
| X | any two | X | 3, 4, 5, 6, 7 |

These lists follow by taking simple paths within the indicated shape. They also show that there is no extra edge inside a component. An adjacent pair already has its edge. Every other pair has an internal path of length three or four. An extra edge would yield either a 4-cycle or a pentagon containing the supposedly extra edge. This deals in particular with pairs of type D even when triangles are present.

Since every vertex lies on a pentagon, the remaining edges pair ports on different components. Contract the components, retaining parallel links. Each simple cycle of $n$ components, including a parallel pair for $n=2$, lifts to a simple cycle for **every** sum of the corresponding costs. Its internal paths are in disjoint vertex sets.

## 2. Choosing exits

Build a path of distinct components starting along any link. Turns are made at the current component, after arriving along a link. Earlier turns already made are called ordinary turns.

* In T offer the exits of types C and U. From the middle port all four side ports are offered. From a side port the middle and the other port of its long branch are offered.
* In X offer both other ports.
* In P offer the two exits of type A, except in the following case. If the preceding two turns were A and the component three steps back was either a T or a P where we turned A, offer the two B exits instead. A starting T three steps back counts even though there was no turn there. Missing history never triggers this exception.

Every offered exit is distinct from the entrance. Four consecutive A turns are impossible. A B turn requires two preceding A turns, and distinct B turns are separated by at least four positions. In particular a B three positions after a B is impossible because the earlier B was at a P where we did not turn A.

If an exit returns to a component on the path, the intervening segment is a simple cycle in the contracted multigraph. This includes the case of two parallel links. For a cycle with $n$ components, the turn at the revisited component is free, while the other $n-1$ turns follow the prescription, including the offered exit being tested. We call the free turn the closing turn.

## 3. Long returns always lift

Use the subset U of X costs when bounding possible obstructions. Let $a,b,c,u$ count the ordinary turns A, B, C, U in this relaxation. Then

$$a+b+c+u=n-1,\qquad a\le3(b+c+u+1),\qquad 4b\le n+2,\qquad a\ge2(b-1).$$

The last inequality counts the two A turns immediately before each B except possibly the first B of the segment.

For $n\ge17$, let $s,s+w$ be the extreme costs at the closing turn. The table gives $2\le s\le w+2$ and $w\le4$. Set

$$m=2a+3b+2c+3u+s,\quad x=a+u,\quad y=b+u,\quad z=c,\quad W=3x+y+4z.$$

The ordinary increments consist of $x$ choices from $\{0,3\}$, $y$ choices from $\{0,1\}$ and $z$ choices from $\{0,3,4\}$. This uses the decomposition of a U increment as one independent choice of each of the first two kinds.

If $y\ge2$, these sums cover $[0,W]$. Start with $[0,y]$ and add the other sets one at a time, keeping an interval because the gaps are at most three. Otherwise $y+z\ge2$ by the bounds on $a,n$. Two copies of $\{0,3,4\}$ cover $[6,8]$ at the top, and a copy paired with $\{0,1\}$ covers $[3,5]$. Hence in either case with $y<2$ we obtain at least $[6,W]$. Put $h=0$ if $y\ge2$ and $h=6$ otherwise.

Since $h+w\le W$, using just the two extreme closing costs yields the whole interval $[m+h,m+W+w]$. Its upper endpoint minus $2m$ is at least $n-3-3b$. This is nonnegative by integrality for $n\ge17$, and is at least 11 if $y<2$. Thus the upper endpoint is at least $2(m+h)-1$ and the interval contains a power of two. This is the content of `Erdos64.Mixed.long_hit`.

## 4. Small returns

For $2\le n\le16$, enumerate nonnegative $a,b,c,u$ under the four displayed constraints. For each closing type take the set of sums, starting from $\{0\}$ and successively adding one entry from each cost set. The complete exceptions are below. The ordinary letters specify multisets, with X replaced by U.

| $n$ | Ordinary | Closing |
|---|---|---|
| 2 | A or C | E |
| 3 | AA | A |
| 3 | BU | B |
| 4 | AAA | D |
| 5 | AAAB or AAAU | A |

In particular the length-six multiset ABBUU with closing B cannot be generated, since there is just one A for the two B turns. No larger $n$ occurs in the table. The length-four exception is itself impossible. The closing D would be in T and the final A would have to be a B by the exit rule.

Two other checks from the same costs will be useful. Without any turn restrictions, a pair of parallel links fails to lift only with types AE or CE. A four-component cycle fails to lift only with types AAAD. Both assertions also follow by adding the two or four small sets in the table.

## 5. There is always an exit

Suppose every offered link returns to a previous component. Under our assumption, each resulting cycle must be among the exceptions. We show that the links together force another cycle.

**At a T.** A C exit could fail only by returning to the immediately preceding T (length two). A U exit could fail only at length three with preceding turn B or length five with three preceding A turns. These require the preceding component to be P. Thus from a side port C and U cannot both fail. From the middle port all four exits are U. They would all have to return to the same P, since the two histories for lengths three and five are incompatible. Every pair of links between this T and P would then need type E in T. The two side ports on the same branch give type C, a contradiction.

**At an X.** The same U test applies to both exits. Two links returning to the same component give a parallel pair containing X, which always lifts.

**At a P offering B.** The preceding two turns were A. The only possible exception is length five, closing at P. Two links to that P would give a parallel pair between pentagons, which always lifts.

**At a P offering A.** The two offered ports are at distance two from each other. If both go to the same component, their parallel pair has a B turn here and always lifts. Otherwise the only possible return lengths are two, three and five. Lengths two and three require different types of preceding component (T and P respectively), so cannot coexist.

If lengths three and five occur, the two offered links and the path of length two between their targets give a four-component cycle with a B turn here. That cycle lifts.

Finally suppose lengths two and five occur. The previous component is T and the length-five cycle has ordinary multiset AAAU with closing A. Its U turn exits T via a side port, since the length-two cycle has type E there. It therefore entered T through the middle port. Replace the last link from T into the current P by the other parallel link. The turn in T stays U, and the turn in the current P changes from A to B. The resulting length-five cycle has types AAABU, which yield 16 by choosing costs $2,2,2,3,7$.

Consequently some offered link reaches a new component at each step. This contradicts finiteness and proves the theorem.

## Checks and limitations

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-pentagons.sh` from this directory. The script runs both Lean developments and the Python audit. The [log](Pentagonal.log) includes the axiom reports. The audit derives the costs by enumerating simple paths in the three shapes. It independently tests the extension step by retaining the last at most five components, allowing any earlier history compatible with the visible suffix. It uses exact symmetries of the port cost tables, tries all distinct assignments of dangerous closing ports and checks the cycles made by each pair of links, including the last path link. Every simultaneous obstruction is eliminated.

The hypotheses still exclude graphs with vertices off the pentagon union and arbitrary higher degrees. The [large-girth theorem](Walks.md) does not show that the remaining vertices can be covered in this way. No claim of priority is made.
