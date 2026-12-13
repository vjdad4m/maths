# A single power-of-two cycle at large girth

## Statement

Let $G$ be a finite simple graph of minimum degree at least three. Write $d=2|E(G)|$ and let $k$ be a nonnegative integer. Suppose

$$d<2^{k(k+1)/2},\qquad \text{every cycle has length greater than }6k+28.$$

Then there is a **single simple cycle** of length $2^e$ for some $6\le e\le k+5$. Chords are allowed. There is no assumption of regularity, connectivity, bipartiteness or expansion. In particular a sufficient order condition is $|V(G)|^2\le 2^{k(k+1)/2}$.

Equivalently, if $G$ has no power-of-two cycle and $k$ is the least integer satisfying the size condition, $G$ has a cycle of length at most $6k+28$. Thus the girth of a counterexample is $O(\sqrt{\log |V(G)|})$. This implication holds separately for each subgraph that still has minimum degree at least three. The argument does **not** rule out all graphs with short cycles.

## Proof

Use the $d$ directed edges (darts) as states. Write $J$ for reversal, viewed also as a permutation matrix. A step from $(u,x)$ chooses $(x,v)$ uniformly over $v\ne u$. Call the transition matrix $P$. It is doubly stochastic and $P^\top=JPJ$. The label of a state is its tail. All sums below count walks with their transition weights.

### Finding a scale with many closed walks

Write $E(X)=\sum_{ab}X_{ab}^2$, $T_n=E(P^n)$, $\Delta_n=T_n-T_{n+1}$. Then $1\le T_n\le T_0=d$ since a doubly stochastic matrix has energy at least one and acts by contraction on either side. The losses $\Delta_n$ are nonincreasing. Indeed,

$$2(E(X)-E(PX))=\sum_{i,j}(P^\top P)_{ij}\|X_i-X_j\|_2^2,$$

where $X_i$ denotes row $i$. Replacing $X$ by $XP$ contracts each difference. In particular $m\Delta_{2m-1}\le T_{m-1}$ for $m\ge1$.

The crucial lower estimate is

$$\operatorname{tr}(P^{2t})\ge T_{t-1}-7\Delta_{t-1}.\tag{1}$$

To see this, set $B=JP$. In the block of darts with common tail of degree $q$, the off-diagonal entries of $B$ are $1/(q-1)$ and the diagonal entries are zero. Since $q\ge3$, the off-diagonal entries $(q-2)/(q-1)^2$ of $B^2=P^\top P$ are at least half the corresponding entries of $B$. Therefore $H=2P^\top P-B$ is doubly stochastic. The Frobenius inner product satisfies

$$2E(PX)-\langle X,BX\rangle=\langle X,HX\rangle\le E(X).$$

Expanding the square gives $E(JX-PX)\le3(E(X)-E(PX))$. For $X=P^{t-1}$, the matrix $Y=JX$ is symmetric. Put $U=PX$. Then

$$E(U)-\operatorname{tr}(U^2)=\tfrac12 E(U-U^\top)\le2E(Y-U)\le6\Delta_{t-1}.$$

This proves (1).

### Removing walks with repeated vertices

Put $t=2m$, $L=2t$, and suppose there is no simple $L$-cycle. In every closed sequence of $L$ steps the labels at times $1,\ldots,L$ have a repetition. Otherwise the labels produce a simple cycle, since $L\ge4$ and the label at time $L$ equals the initial one.

Let $M_i$ be $P^i$ with entries between unequal labels set to zero. A fixed pair of positions with separation $i$ contributes $\operatorname{tr}(M_i P^{L-i})$ to the sum counting repeated pairs. Rotating the trace and exchanging the two positions gives the same quantity with $i$ replaced by $L-i$. Thus we need only bound this term for $1\le i\le t$. We use the loose bound $L^2$ on the number of pairs. In Lean, [WalkCollisions](WalkCollisions.lean) implements the union bound recursively and extracts a walk with distinct labels from any strict surplus.

Assume all cycles have length greater than $2r$. Let $A$ be the doubly stochastic matrix averaging over darts with a common tail. Entrywise,

$$M_i\le (2/2^r)A.\tag{2}$$

For $1\le i\le r$ a return to the same tail is impossible. A nonbacktracking walk with a repetition would contain a short cycle. For $i\ge r+1$, condition on the state $r+1$ transitions before the end. Its own edge is fixed. The following $r$ edges must lead from its head to the specified final tail $x$. There is at most one such nonbacktracking path, since two different paths would give a cycle of length at most $2r$. Each prescribed choice has probability at most $1/2$. Selecting the specified final dart at $x$ costs at most $1/(\deg(x)-1)\le2/\deg(x)$. This proves (2). The proof in [WalkDarts](WalkDarts.lean) handles potential intersections by extracting a short detour around the first differing edge.

Since $L-i\ge2m$, split $P^{L-i}$ into two powers with exponents at least $m-1$. The Frobenius inequality and contraction by $A$ give $\operatorname{tr}(A P^{L-i})\le T_{m-1}$. Summing over pairs now gives

$$\operatorname{tr}(P^{2t})\le (2t)^2(2/2^r)T_{m-1}.\tag{3}$$

### Iterating the missing lengths

Take $r=3k+14$. For $j=1,\ldots,k$ let $m=2^{j+3}$ and $t=2m$. Then $m(2t)^2(2/2^r)\le1$. If length $2^{j+5}$ is absent, (1), (3) and the loss bound imply

$$m T_{2m-1}\le 8T_{m-1},\qquad 2^j T_{2^{j+4}-1}\le T_{2^{j+3}-1}.$$

If every listed length is absent, multiplication yields $2^{k(k+1)/2}\le T_{15}\le d$, contradicting the size condition.

## Robustness under deletion

There is a stronger version with no girth condition on the original graph. Let $F$ be obtained by deleting edges of $G$. Continue to use the **original** dart count $d$, and let $f$ be the number of deleted darts, twice the number of deleted edges. If

$4d<2^{k(k+1)/2},\qquad 4f(2^{k+4}-1)\le d,$

then $F$ contains either a cycle of length at most $6k+28$ or a simple cycle of length $2^e$ with $6\le e\le k+5$. No minimum-degree condition is imposed on $F$. For instance, deleting a matching from a cubic graph may produce many degree-two vertices. The girth version of this implication is `Erdos64.Walks.robust`.

### Proof of the extension

Let $K$ be diagonal projection onto undeleted darts. Replace $P$ by $R=KPK$. A walk that touches a deleted dart contributes zero. The surviving walks retain their original weights. In particular transition probabilities along good edges have the same upper bounds, so (2) and (3) still hold when $F$ has no short cycles. In (2) the averaging matrix $A$ still uses the degrees of $G$. Row sums of $R^j$ are at most one.

To check (1), first note that $K$ commutes with $J$, so $R^\top=JRJ$. Second, decompose the loss $E(X)-E(RX)$ across the three steps $X,KX,PKX,KPKX$. Each of the two projection losses has the form $E((I-K)Z)$ and the middle loss is the sum of squared row differences from the first proof. Each decreases when we replace $X$ by $XR$, since right multiplication by $R$ contracts every row. The losses are therefore nonincreasing along the powers of $R$. Finally,

$
\begin{aligned}
E(JX-RX)&\le E(X)-E(KX)+E(JKX-PKX)\\
&\le E(X)-E(KX)+3(E(KX)-E(PKX))\\
&\le 3(E(X)-E(RX)).
\end{aligned}
$

The first line separates the rows deleted by $K$ from the others. The rest of (1) is unchanged.

It remains to lower-bound energy despite the deleted mass. Left multiplication by $P$ preserves the total sum of entries. For a nonnegative matrix with row sums at most one, left multiplication by $K$ loses at most $f$. Thus the total mass of $R^n$ is at least $d-2fn$. At $n=2^{k+4}-1$ this is at least $d/2$, so Cauchy–Schwarz gives $E(R^n)\ge1/4$. The same iteration would give $2^{k(k+1)/2}\le4d$ if all listed lengths were absent.

### Consequence for every counterexample

Fix $k$ with $4d<2^{k(k+1)/2}$. If $G$ is power-free, every set of at most $\lfloor d/(8(2^{k+4}-1))\rfloor$ edges misses at least one cycle of length at most $6k+28$. Repeatedly delete all edges of one such cycle. We obtain at least

$1+\left\lfloor\frac{d}{8(6k+28)(2^{k+4}-1)}\right\rfloor$

pairwise edge-disjoint cycles of length at most $6k+28$. In cubic graphs these cycles must also be vertex-disjoint, since two edge-disjoint cycles through one vertex require four incident edges. With $k$ chosen minimally, the bound is $d^{1-o(1)}$ as $d$ grows. It does not show how to combine their lengths into a **single** power-of-two cycle.

The deletion count, avoidance and greedy selection are kernel checked in [WalkShort](WalkShort.lean) as `missing_darts`, `short_avoiding` and `many_short`. The floor formula restates the integer parameter of the last theorem. The cubic observation and asymptotic restatement are written consequences.

## Checking the result

Run the following command here with the repository Lean pin and a built Mathlib v4.19.0 checkout.

```sh
MATHLIB=/absolute/path/to/mathlib4 ./check-walks.sh
```

The entry point builds [WalkEnergy](WalkEnergy.lean), [WalkCollisions](WalkCollisions.lean), [WalkSurvival](WalkSurvival.lean), [WalkDarts](WalkDarts.lean), [WalkScales](WalkScales.lean) and [WalkShort](WalkShort.lean) in a fresh temporary directory. The original high-girth theorems are `Erdos64.Walks.single` and `Erdos64.Walks.single_of_order`. The [axiom reports](Walks.log) list only Lean's standard propositional extensionality, classical choice and quotient soundness. There is no finite enumeration assumption, external solver certificate or native evaluation in the proof.

The [Erdős problem page](https://www.erdosproblems.com/64) gives the general question. For related nonbacktracking counts see [§8 of the MathLab manuscript](https://hexagonmath.org/pdf/2612.01080v1). No claim of priority is made for this result or its ingredients.
