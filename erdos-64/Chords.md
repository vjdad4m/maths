# Chords force a circumference gap

**Theorem.** Suppose a finite simple cubic graph $H$ has no cycle of length $m$ with a power of two in $[2m,3m]$. Then on every cycle of length $n$ more than $n/12$ vertices have a neighbour outside the cycle. In particular every cycle satisfies
$$
37n < 36\,|V(H)|.
$$
Thus the triangle expansion of a cubic graph with a cycle covering at least $36/37$ of its vertices satisfies Erdős #64. This includes every Hamiltonian cubic graph as the input to the expansion. See [the triangle argument](ClawFree.md) for the application to claw-free cubic graphs.

This is a written proof. [Lean](Chords.lean) checks the conditional inequalities, including the crossing order and the final bound. The disjoint selection, placement of the chord centres and geometric arguments supplying the counts are on paper.

## Short chords

Fix a cycle $C$ of length $n$. As before, its length and all other cycle lengths are *permitted*. Write
$$
n=p+\delta,\qquad p=2^k,\qquad 0<3\delta<p
$$
using the permitted interval containing $n$. Here $n\ge5$ and $p\ge4$, so $p/2$ is an integer. A permitted length at most $p$ is strictly less than $2p/3$. A permitted length greater than $p/3$ must be greater than $p/2$. These follow by testing the powers $2p$ and $p$, respectively.

A chord has cyclic distance $d\le n/2$. The two cycles obtained from it have lengths $d+1$ and $n-d+1$. In particular $d\ge4$. Cubicity makes all chords a matching. Call a chord short if $d\le\delta$, and balanced otherwise. Let $S,B$ be the numbers of vertices incident to short and balanced chords, respectively.

Choose short chords greedily in decreasing order of $d$, keeping their shorter closed rim arcs vertex-disjoint. Each rejected arc meets an earlier selected arc of at least its length, so at least one endpoint lies on that selected arc. Indeed, an arc entering and leaving through both ends of a selected arc would have to be strictly longer. A selected arc of length $d$ contains its own two chord endpoints and at most $d-1$ further endpoints. It can therefore account for at most $d$ chords including its own.

Shortcut all selected arcs one at a time. Each replacement gives a simple cycle and reduces its length by $d-1\le\delta$. Starting above $p$, such a step cannot pass below $2p/3$ because $\delta<p/3$. Thus every step stays strictly above $p$. Summing over the chosen arcs gives
$$
\sum(d-1)\le\delta-1,\qquad
3S\le6\sum d\le8\sum(d-1)\le8(\delta-1). \tag{1}
$$

## Balanced chords and their centres

Suppose there is a balanced chord. Then $n-d+1\le p$ so $3(n-d+1)<2p$. In particular $d+1>p/3$ and hence $d+1>p/2$. Since $p/2$ is integral this gives $d\ge p/2$. Write $W$ for the largest imbalance $n-2d$ of any balanced chord. We have
$$
0\le W\le\delta,\qquad 3W+3\delta+6<p. \tag{2}
$$

Number the vertices cyclically modulo $n$. Give a balanced chord with endpoints $u,v$ the centre coordinate $c=u+v\bmod n$. To interpret this coordinate, double the scale of the rim, so it has circumference $2n$ with vertices at even integers. For any lift of $c$ to the real line by multiples of $n$, the endpoints have doubled coordinates
$$
c-D,\quad c+D\pmod{2n},
\qquad \frac{n-W}{2}\le D\le\frac{n+W}{2}.
$$
Here $D$ is either $d$ or $n-d$. Changing the lift by $n$ interchanges these choices and swaps the two endpoints.

Let $s$ be the shorter centre distance modulo $n$ for two balanced chords. Call the centres near when $s\le\delta+1$. Otherwise the chords necessarily cross. To see this, orient and translate coordinates so that lifts of the centres are 0 and $s$, with corresponding endpoint distances $D,E$. Since $s>W$ and $s\le n/2$, the doubled coordinates are strictly ordered as
$$
-D < s-E < D < s+E < 2n-D.
$$
Thus the two chords together with either pair of opposite rim arcs give two simple cycles. In the original scale their lengths are $s+2$ and $n-s+2$. As the latter is at most $p$, the same interval test gives $3(n-s+2)<2p$ and thus $s+2>p/3$. So $s+2>p/2$, i.e. $s+1\ge p/2$. Together these give
$$
3s>p+3\delta+6,\qquad 2s+2\ge p. \tag{3}
$$
This argument only uses crossings in the separated case.

## Counting the endpoints

Nearness is transitive. If two distances are at most $\delta+1$, a third of at most $2(\delta+1)$ cannot satisfy (3), since $3\delta<p$. There are at most two classes. Three pairwise separated centres in cyclic order would give three gaps each exceeding $(p+3\delta+6)/3$, more in total than $n$.

Each class lies in an arc of length at most $\delta+1$. Indeed $3(\delta+1)<n$ by (2). Take lifts within distance $\delta+1$ of one member. The span of these lifts is at most $2(\delta+1)$, so if it exceeded $\delta+1$ the two extremes would be separated in both directions. Use the actual extremes as the ends of the covering arc. No point of another class can lie in this arc. In the two-class case the two arcs are disjoint, since overlapping arcs of these lengths would put an endpoint of one inside the other.

Write $T$ for the sum of the arc lengths. An arc of length $t$ covers centres whose endpoints lie in two intervals of length at most $t+W$ in doubled coordinates. Each interval contains at most $(t+W)/2+1$ even integers. Thus a single class gives
$$
T\le\delta+1,\qquad B\le T+W+2.
$$
For two classes both gaps between the arcs satisfy the lower bounds in (3), because their endpoints belong to different classes and each gap is at least the shorter distance. Subtracting these gaps from $n$ gives
$$
3T+3\delta+12<p,\qquad T\le\delta+2,\qquad B\le T+2W+4.
$$

Put $X=n-S-B$. These are exactly the vertices with a third edge leaving the cycle. With at most one class, including the case $B=0$, (2) or the zero count gives $3B\le p+3$. By (1),
$$
12X\ge8p-20\delta+20>p+\delta.
$$
With two classes the bounds for $T$ and (2) give $B\le p-3\delta-4$ and $B\le3\delta+6$. Consequently
$$
12X\ge\max(16\delta+80,\ 12p-56\delta-40)>p+\delta.
$$
For the last inequality use the first term if $p\le 15\delta+79$ and the second otherwise. Finally $X\le3(|V(H)|-n)$ by cubicity, proving the circumference bound.

## Verification and limits

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-claw.sh` with the pinned toolchain. [The chord audit](audit_chords.py) fixes the first chord by rotation and reflection, then tests all balanced second chords with distinct endpoints for every permitted rim length through 170. The [log](ClawFree.log) also records the Lean axiom reports.

The proof bounds edges leaving a cycle. It does not show that some cycle in every cubic graph violates this bound. No claim of priority is made.
