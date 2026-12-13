# Two adjacent vertices outside the pentagon cover

**Written theorem.** A finite simple cubic graph in which exactly two vertices lie on no pentagon, and those two vertices are adjacent, has a simple cycle of power-of-two length. Together with [the covered case](MixedPentagons.md) and [the one-vertex case](Singleton.md), this handles any nonempty cubic graph whose uncovered vertices are contained in the endpoints of one edge.

## Starting at the exceptional edge

Suppose no such power-of-two cycle exists. Write $R=uv$ for the exceptional edge. Use the [P, T and X components and costs](MixedPentagons.md#1-components-of-the-pentagon-union) on all other vertices. Every pentagon avoids $u,v$. All ordinary ports have one link each outside their component. At the root block $R$ label the two free slots at $u$ by 0 and 1, and those at $v$ by 2 and 3. Start the path of distinct blocks from slot 0.

A turn at $R$ between different slots costs **S = 1** on the same side and **Q = 2** on opposite sides. Costs include one external link. A same-side turn uses only one vertex and an opposite-side turn traverses $uv$ once. Every simple cycle of blocks, including a parallel pair, therefore lifts to a vertex-simple cycle by choosing one simple internal path per block. It is forbidden if any lift has power-of-two length, or if it uses $R$ and has a lift of length five. A pentagon away from $R$ is allowed.

Use the [singleton routing rule](Singleton.md#1-the-extra-component), starting with $R$ in place of the singleton. In P offer both A exits, switching to both B exits if the previous two turns were A and the block three positions back was T or a P turning A. In X offer both exits. In T offer C and U with two early exceptions. At position 1, or at position 3 after AA, offer only U. Every entrance to T has such an exit. At position 1 returns SU and QU give 4 and 8 respectively. At position 3 returns SAAU and QAAU give 8 and 16. A return to either preceding P gives U or AU together with a closing A or B, all admitting 8. So the early U exits always reach a fresh block.

## Controlling lengths

We will allow one repair in which the path begins with **four** A turns. Afterwards resume the normal rule. Returns avoiding $R$ are still covered by the [ordinary argument](MixedPentagons.md#3-long-returns-always-lift). A suffix starting at position 1 uses its own closing turn there, so it retains at most three of the initial A turns. The only changed decision, at position 4, cannot invalidate the rule on such a suffix. Position 1 was P, with its original A turn now outside the list of ordinary turns. All later decisions obey the rule.

For returns to $R$, let $n$ include both the root block and the current end. Write $a,b,c,d$ for the ordinary counts of A, B, C and U, treating X as U for this bound. Then

$$n=1+a+b+c+d,\quad a\le3(b+c+d+1)+1,\quad 4b\le n,\quad a\ge2b.$$

Only the initial run of A can have the extra turn. The first B is at position 4 or later, and successive B indices differ by at least four, with two preceding A turns for each B.

For $n\ge17$ write $s=1$ or $2$ for the root cost, $m=2a+3b+2c+3d+s$ and $W=3(a+d)+(b+d)+4c$. The ordinary increments are independent choices from $a+d$ copies of $\{0,3\}$, $b+d$ copies of $\{0,1\}$ and $c$ copies of $\{0,3,4\}$. If $b+d\ge2$ they cover $[0,W]$. Otherwise $b+d+c\ge2$ by the bound on $a$, and the [interval calculation](MixedPentagons.md#3-long-returns-always-lift) gives $[6,W]$. In either case

$$W-m=n-1-3b+c-s\ge n-3-3b.$$

This is nonnegative for $4b\le n$ and $n\ge17$, and at least 11 when $b+d<2$. Hence the available interval ends at least at twice its lower endpoint minus one. It contains a power of two. Lean checks the relaxed inequality in [`Erdos64.Mixed.long_hit`](MixedPentagons.lean) with $w=0$.

For $2\le n\le16$, direct addition with those inequalities leaves the following possible misses. Letters are multisets, and $A^i C^{5-i}$ ranges over $0\le i\le4$.

| Root | Possible misses by number of blocks |
|---|---|
| S | 2 (A, C), 3 (AU, CU), 5 (AAAA), 6 ($A^i C^{5-i}$), 7 (AAAAAB, AAAABC), 8 (AAAAAAC), 9 (AAAAAAAB, AAAAAAAU) |
| Q | 3 (AA, AC, CC), 5 (AAAB, AAAU), 9 (AAAAAAAC) |

Before repair, the length-nine rows require seven A turns separated by at most one other letter, impossible with runs of at most three. After repair we check through nine blocks. No longer return to the root can obstruct a choice. If none of the offered links goes to the root, the ordinary proof supplies a fresh block.

## Simultaneous obstructions and repairs

[The audit](audit_singleton.py) enumerates the histories in order, with exact symmetries of the ordinary port cost tables. It tests every assignment of all offered exits to free old slots. It checks the fundamental returns and every cycle made by a pair of closing links and the intervening segment, including the incoming link to the end as a possible member of a pair. It rejects length five only on cycles through $R$. These are all the remaining rows, where the word gives earlier turns starting at position 1.

| Stage | Blocks | Earlier turns | End and offer | Targets | Root slots |
|---|---:|---|---|---|---|
| Original | 7 | AAABA | P offers A | 0, 2 | 1 |
| Original | 5 | AAA | P offers B | 0, 0 | 2, 3 |
| After four initial A | 7 | AAAAB | P offers A | 0, 2 | 1 |

**AAABA.** At $P_5$ try the other A exit. Either root cost with AAABA gives 16. A link to $P_1$ gives a four-pentagon cycle through $P_2,P_6,P_5$. A link to $P_2$ gives one through $P_3,P_4$. A link to $P_3$ gives turns B and A with either closing turn, yielding 8. A link to $P_4$ or $P_6$ gives a parallel pair between pentagons. So the alternate goes to a fresh block. If the new end were also blocked, the first row would require slot 1 again. It is already occupied by the old $P_6$.

**AAA.** The two B links at $P_4$ end at the far slots 2 and 3. Try both A exits at $P_4$. A link to slot 1 paired with one of the known B links has root cost Q and a P turn A or B, giving 4 or 5 through the root. A return to $P_1$ gives a four-pentagon cycle and one to $P_3$ a parallel pair. Both A exits cannot go to $P_2$ since they too would be a parallel pair. Thus take a fresh A exit. Reserve both far slots and both B ports at $P_4$ in the new history.

**AAAAB.** In the repaired history label the entrance of $P_4$ by 0 and the chosen A exit by 1 cyclically. Use the known link from $v$ to port 2, adjacent to 1. Follow the path through $P_5,P_6$ and return via slot 1 at $u$. The turns at $R,P_4,P_5,P_6$ are Q, A, B, A. Choosing $2+5+4+5=16$ gives a single simple cycle.

The first repair can occur only at position 6 and cannot fail twice. The second can occur only at position 4 and its only later obstruction gives the displayed cycle. Thus one could continue to arbitrarily many distinct blocks in a finite graph, a contradiction.

## Verification

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-pentagons.sh`. In addition to the turn audit, the script builds the uncontracted local graphs with the two physical root vertices. It checks 65 alternative assignments by enumerating simple cycles through length 16 and separately checks the final 16-cycle. See [Pentagonal.log](Pentagonal.log). Only the long-return arithmetic and the earlier pentagon-factor results are checked in Lean here. The decomposition, finite Python checks and continuation argument remain outside the kernel.
