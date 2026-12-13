# Allowing a single exceptional vertex in the pentagon cover

**Written theorem.** Let $G$ be a nonempty finite simple graph of minimum degree at least three. Suppose there is a vertex $S$ such that every other vertex has degree three in $G$ and belongs to a pentagon **avoiding $S$**. Then $G$ has a single simple cycle of length a power of two. The degree of $S$ can be arbitrarily large. In particular the result covers a cubic graph with just one vertex off its pentagons.

The long-length arithmetic is checked in Lean. The short cases use the finite Python audit below, and the graph argument is on paper.

## 1. The extra component

Suppose no power-of-two cycle exists. Use [the component decomposition and exit rule](MixedPentagons.md) on the union of pentagons in $G-S$. Its vertices have degree at most three there. The overlap proof only needs this upper bound, and a vertex on a pentagon has degree three in the original graph. Each port has one remaining link in $G$. The argument excluding extra links within a component applies unchanged, as such a link would also lie in $G-S$.

Keep $S$ as one extra component with its incident links. A simple cycle in the contracted multigraph, including a pair of parallel links, lifts by choosing simple internal paths between the two distinct ports in each component. At $S$ one simply joins the two links at their common vertex. Since the component vertex sets are disjoint the resulting cycle is vertex-simple. Its length is the sum of the costs below, which include one link at each visited component.

| Component | Turn | Allowed costs |
|---|---|---|
| $S$ | any two different links | 1 |
| P | A, adjacent ports | 2, 5 |
| P | B, ports at distance two | 3, 4 |
| T | C, U, D, E | respectively $\{2,5,6\},\{3,4,6,7\},\{3,5,6\},\{4,5,7\}$ |
| X | any distinct ports | 3, 4, 5, 6, 7 |

Start a path of distinct components at $S$, taking any link. At T offer C and U, at X both exits, and at P offer the two A exits unless the last two turns were A and the component three steps back was T or a P turning A. In that case offer both B exits. At the beginning $S$ never triggers this exception. All earlier T turns in the path use C or U. The closing turn at a revisited component is unrestricted.

## 2. Short obstructions

Suppose the current end has no offered link to a fresh component. If no offered link returns to $S$, the ordinary proof in [sections 3–5](MixedPentagons.md#3-long-returns-always-lift) applies to the other components. Its restrictions on every suffix still hold. In particular a run of four A turns would trigger the switch at its fourth turn.

For a return to $S$ write $n$ for the number of components, counting $S$ and the current end. Count ordinary turns as $a,b,c,u$ for A, B, C, U, using the U subset of X costs. The inequalities are

$$n=a+b+c+u+1,\qquad a\le3(b+c+u+1),\qquad4b\le n,\qquad a\ge2b.$$

The first B needs two preceding A turns, and successive B turns are at least four positions apart. For $n\ge17$, `Erdos64.Mixed.long_hit` with $s=1,w=0$ supplies a power of two. For $2\le n\le16$ direct addition gives only the following possible misses, before enforcing the order.

| $n$ | Ordinary multiset |
|---|---|
| 2 | A or C |
| 3 | AU or CU |
| 6 | five letters in A,C with at least one C |
| 7 | AAAAAB or AAAABC |
| 8 | AAAAAAC |

The last row is impossible. It would require AAACAAA, and the T turning C triggers B at the last position. In fact we include that entire length in the finite audit.

Number the components from $S=0$. Enumerating the possible assignments of **all** offered links back to earlier components leaves the following table. A word here gives the turns in order at positions 1 through 5. The current component is at position 6.

| Earlier turns | End | Offered | Targets |
|---|---|---|---|
| AAABA | P | A | 0 and 2 |
| AACAA | P | B | 0 and 0 |
| CAABA | P | A | 0 and 2 |

The check in `audit_singleton.py` generates paths through position 7 using exact symmetries of the cost tables. For each offered exit, it retains only targets whose fundamental return misses every power of two. It assigns distinct free ports, and checks the cycle made by each pair of closing links and the intervening path, including the existing incoming link among the choices of a pair. At $S$ the first link plus four other slots suffice because at most four exits are offered, and every pair of slots has cost one. This overestimates the options if the degree is smaller. No port capacity at a higher-degree vertex is silently truncated by the test.

**Negative control.** In the middle row use $S,P,P,T,P,P,P$, entering the last pentagon at 0 with exits 2 and 3 both going to $S$. Each long return has costs summing to $\{14,15\}\cup[17,31]$, and the parallel pair gives only 3 and 6. The audit also builds the uncontracted partial graph and enumerates its simple cycles directly. No power of two occurs. This disproves the unmodified forward rule. The partial graph has unused ports and is not a counterexample.

## 3. Changing the earlier exit

At position 1, if the component is T, take a U exit. It must reach a new component since a U return to $S$ gives 4. If the first two turns were AA and position 3 is T, take a U exit there too. It cannot return to $S$ since SAAU gives 8. A return to position 1 or 2 would have costs AU or U plus an A or B closing turn, and all four combinations give 8. Thus these choices are always available and exclude the last two rows.

Consider the remaining row. All six components after $S$ are pentagons, denoted $P_1,\ldots,P_6$. The final pentagon has a link to $S$ and one to $P_2$. Go back one step and inspect the **other A exit at $P_5$**. Its target cannot be

* $S$, because SAAABA gives 16,
* $P_1$, because $P_1,P_2,P_6,P_5$ would be a four-pentagon cycle,
* $P_2$, by the four-pentagon cycle through $P_3,P_4$,
* $P_3$, because the cycle through $P_4$ has turns B and A and either closing turn gives 8,
* $P_4$ or $P_6$, because parallel pentagon links always lift.

Here every four-pentagon cycle lifts, as is checked by summing the two choices per turn. So the other exit reaches a fresh component. If it too gives a dead end, the table makes it another pentagon $P'_6$ with an A exit to $S$. Now $S,P_6,P_5,P'_6$ is a simple contracted cycle with costs $1,2,3,2$. At $P_5$ its ports are the two neighbors of the old entrance and thus form a B pair. This gives a simple 8-cycle, a contradiction.

It follows that we can pass position 6, changing the last link if needed. The table allows no later dead end. This would yield paths of arbitrarily many distinct components in a finite graph, completing the argument.

## Verification

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-pentagons.sh` here. The script checks the earlier pentagon-factor proof, the strengthened long-return lemma, the original mixed audit and [the singleton audit](audit_singleton.py). See [the captured output](Pentagonal.log). The finite obstruction tables depend on the Python code, including its cost-table symmetries. The full exceptional-vertex theorem has not been formalized.
