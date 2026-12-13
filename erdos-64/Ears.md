# Short paths off a cycle and a test at a longest path

Let $H$ be a nonempty finite simple cubic graph of order $m$. Call a length $\ell$ **permitted** if $[2\ell,3\ell]$ contains no power of two. Suppose every simple cycle of $H$ has permitted length. Then the following statements hold.

* **Written proof, no search.** Every cycle of length $n$ in $H$ satisfies $7n<6m$. In particular the triangle expansion of a cubic graph with a cycle covering at least $6/7$ of its vertices satisfies Erdős #64.
* **With the finite endpoint test through 512.** A connected $H$ must have a cycle longer than 512. The count here gives $m\ge744$. [Counting the neighbours of a shortest such cycle](Ports.md) improves this to **1,150**. By [triangle contraction](ClawFree.md#1-contraction-and-the-permitted-lengths), this gives a computational lower bound of **3,450** for a power-free claw-free cubic graph, by applying the argument to a component.

The second statement depends on the two external searches below. [Lean](Rotations.lean) proves the longest-path reduction and the conditional implications. The geometric counts and triangle contraction are written arguments. No claim is made about priority or a solution for general minimum degree three.

## 1. Counting external neighbours

Fix an $n$-cycle $C$, called the rim. By the [length test](ClawFree.md), write
$$
n=p+\delta,\qquad p=2^k,\qquad k\ge2,\qquad 0<3\delta<p.
$$
Testing $2p$ shows that a permitted length at most $p$ is strictly less than $2p/3$. Testing $p$ excludes the interval $[p/3,p/2]$. Among lengths 3 to 16 only 5, 9 and 10 are permitted.

Use every chord of the rim as a path of length $b=1$. At each outside vertex adjacent to at least two rim vertices choose two of them and take the path of length $b=2$ through it. These paths are pairwise vertex-disjoint by cubicity and the choice of at most one pair at each outside vertex. Call them ears. For each ear let $d\le n/2$ be the shorter rim distance between its ends. The cycles of lengths $d+b$ and $n-d+b$ are permitted. In particular $d+b\ge5$ and $d>b$.

Call an ear **short** if $d<\delta+b$, and **balanced** otherwise. Let $S,B$ count their respective endpoints. The other $n-S-B$ vertices of the rim have distinct outside neighbours. Indeed, after choosing a pair, at most one rim incidence remains at each outside vertex. Consequently
$$
2n\le m+S+B,\qquad S,B\ \text{even}. \tag{1}
$$

## 2. Short ears

Process the short ears by decreasing $d$, keeping their shorter closed rim arcs vertex-disjoint. Replacing the selected arcs one at a time by their ears gives simple cycles. Each step saves $d-b\le\delta-1$ edges and so cannot jump from above $p$ to below $2p/3$. Every intermediate length must stay above $p$. Hence
$$
\sum_{\rm selected}(d-b)\le\delta-1.
$$

Charge each rejected arc to an earlier selected arc that it meets. A rejected arc has length $j\le d$ and at least one endpoint strictly inside the selected arc. To enter and leave through both ends would require a longer arc, as all endpoints are distinct. Thus the number $c$ of ears charged to one selected arc, including its own, is at most $d$. In fact
$$
6c\le 7(d-b). \tag{2}
$$
This follows from $c\le d$ if $d\ge7b$. For smaller $d$ the list of permitted lengths leaves only the following cases.

* If $d+b=5$, every charged cycle is a pentagon. [Distinct pentagons are disjoint](ClawFree.md#4-choosing-a-pentagon), so $c=1$.
* For $(d,b)=(7,2)$ the chosen cycle has length 9. A rejected arc and its ear of length $e$ give a cycle of length $j+e=5$ or 9. The two cycles intersect in a single rim path of length $i>0$. Indeed the short arcs together have length less than $n$ and the ears are disjoint. The symmetric difference is a cycle of length $9+j+e-2i$, forcing $i=2$ for the pentagon and $i=4$ for the 9-cycle. Thus $i<j$. The endpoint inside the selected arc is two or four steps from either end. There are at most four such points, so $c\le5$.
* For $(d,b)=(8,2)$, if $c=8$ each of the seven interior points must be used by a different rejected arc. Each such arc crosses an end, so $0<i<j$. The permitted length $10+j+e-2i$ with $j+e$ in $\{5,9,10\}$ forces $i$ odd. This uses the restriction through 16 and allows the larger values 17 and 18. The case $i=1$ with $j+e=10$ is included. Only four positions are odd when measured from either end, a contradiction. Thus $c\le7$.

Summing (2) gives
$$
3S\le 7(\delta-1). \tag{3}
$$

## 3. Balanced ears

Suppose $B>0$. For a balanced ear $n-d+b\le p$, so $3(n-d+b)<2p$. This gives $d+b>p/3$ and hence $d+b>p/2$. Let $W$ be the largest imbalance $n-2d$ and $D$ the largest length $b$ among balanced ears. Applying the preceding inequalities to each ear separately gives
$$
W\le\delta+2D-2,\qquad 3W+3\delta+6<p,\qquad 3\delta+6D<p. \tag{4}
$$
The two maxima may occur at different ears.

As in [the chord argument](Chords.md), label the rim modulo $n$ and give an ear with ends $u,v$ the centre $u+v\bmod n$. In doubled coordinates the rim has circumference $2n$ with vertices at even integers. For any lift $c$ of the centre modulo $n$, the endpoints have coordinates $c-F,c+F$ modulo $2n$ with
$$
(n-W)/2\le F\le(n+W)/2.
$$
Indeed $F$ is either $d$ or $n-d$, interchanged on lifting the centre by $n$.

Put $R=\delta+2D-1$. Call centres near if their shorter distance $s$ modulo $n$ is at most $R$. Otherwise $W<s\le n/2$. Lifting the centres to 0 and $s$ after translation, the endpoints alternate in the order
$$
-F<s-G<F<s+G<2n-F.
$$
Here $G$ is the second value of $F$. The order follows from $|F-G|\le W$ and $n-W\le F+G\le n+W$. Taking the two ears with either pair of opposite rim arcs gives cycles of lengths $s+a$ and $n-s+a$, where $2\le a\le2D$ is the sum of their lengths. Since $n-s+a\le p$, we obtain $3(n-s+a)<2p$ and $s+a>p/2$, as before. Thus
$$
3s>p+3\delta+6,\qquad 2s+6\ge p. \tag{5}
$$

Inequality (4) and $D\le2$ give $3R<n$ and $6R\le p+3\delta+6$. Hence nearness is transitive by (5) and the triangle inequality. Three separated centres would give three cyclic gaps whose sum exceeds $n$, so there are at most two classes.

Each class fits in an arc of length at most $R$. Lift its centres within $R$ of any one member. The span is at most $2R$ and therefore at most $R$, since a larger span would put the extremes more than $R$ apart in both directions. Use the actual extremes. The arcs for two classes are disjoint, since overlap would put an extreme of one class within $R$ of the other.

A class of span $t$ has its endpoints in two doubled intervals of length $t+W$, each containing at most $(t+W)/2+1$ even integers. Write $T$ for the sum of the spans. One class gives
$$
T\le\delta+3,\qquad B\le T+W+2.
$$
For two classes both gaps between arcs satisfy (5), which gives
$$
T\le\delta+6,\qquad 3T+3\delta+12<p,\qquad B\le T+2W+4.
$$

## 4. Consequences of the count

These are the hypotheses `EarCount` in [Ears.lean](Ears.lean). With at most one class, $3B\le p+8$, giving $6m\ge10p-2\delta-2>7n$ by (1) and (3), since $3\delta<p$. With two classes $B\le3\delta+14$ and $3B\le3p-9\delta-15$. Hence
$$
6m\ge\max(12p-20\delta-70,\ 6p+16\delta+44)>7n.
$$
Use the second term for $p<9\delta+44$ and the first otherwise.

If $n>512$, either $p\ge1024$ or $p=512$. The former case already gives $m\ge744$. In the latter, $1\le\delta\le170$ and $S\le2\lfloor7(\delta-1)/6\rfloor$. For $B>0$, use $W\le\min(\delta+2,168-\delta)$, and for two classes $T\le\min(\delta+6,166-\delta)$. Rounding the bound for $B$ down to an even integer gives $2n-S-B\ge744$. The lemma `ear_cutoff` checks this last step by splitting at $\delta=82,83,84$.

## 5. From a longest path to the endpoint test

Assume now that $H$ is connected. Among all oriented longest simple paths $v_0,\dots,v_{L-1}$ maximize the index $j$ of a neighbour of $v_0$ on the path. Such an index exists and $j\ge2$ because $v_0$ has three neighbours and none can be outside a longest path. Set $n=j+1$. The first $n$ vertices form a cycle. If $n=L$, the circumference bound leaves vertices outside this cycle. By connectivity there is an edge to the outside, so we could start outside and traverse the cycle to obtain a longer path. Thus $n<L$.

Consider the induced graph on this prefix with **attachment** $v_j$. It contains the rim, has maximum degree three and the attachment has degree two since it has an edge to the tail. Any Hamiltonian path on the prefix ending at $v_j$ can be spliced to the same tail. Its initial vertex has no neighbour outside the resulting longest path, and no neighbour in the tail by maximality of $j$ over *all* longest paths. Therefore its degree within the prefix is three.

The proposition `EndpointTest N` in [Rotations.lean](Rotations.lean) excludes such a prefix for $3\le n\le N$. It assumes only a simple undirected graph on the labelled rim, permitted cycle lengths, maximum degree three, degree at most two at the attachment and the endpoint condition just proved. There is no parity restriction. The Lean proof uses attachment $n-1$. Reverse labels by $i\mapsto n-1-i$ and reverse paths to start the search at 0. The theorem `long_cycle` then gives a cycle longer than $N$ under that finite premise and the weaker circumference inequality $37n<36m$ implied by Section 4.

## 6. Reproducing the finite premise

Start with a bare rim. Additional edges must be a matching of chords avoiding 0. Find a Hamiltonian path from 0 to a currently unmatched vertex $y$. If none exists, report a survivor. Otherwise any target extending this graph still contains that path, so $y$ needs a chord. Try every other unmatched nonzero vertex $x$ except rim neighbours. Reject $xy$ exactly when some simple $y$–$x$ path plus this new edge gives a forbidden cycle. A path with $k$ vertices gives a $k$-cycle. No other new cycle is possible. Each branch adds a chord, so induction on the free labels covers every target.

* [The direct implementation](rotations_direct.cpp) walks the full rim in both directions. After a rim step it can continue or take the chord at the current vertex. After any chord step it tries both rim directions again. A vertex reached by a chord already has a partner and cannot be a free endpoint.
* [The compressed implementation](rotations.cpp) marks 0 and the chord endpoints. To find an unfinished Hamiltonian endpoint it retains the first and last interior vertices of each long stretch between marks. In any spanning path starting at 0 all edges between consecutive interior vertices are forced. Omitting such an edge would require both vertices of degree two to be path endpoints, although one endpoint is already 0. Contracting or expanding the inner chain therefore preserves existence of the required path.
* For cycle pruning the compressed implementation uses **original distances**. Mark $y$ as well. A simple walk to a marked vertex with $\ell$ edges already used may go into a stretch in either available direction, except directly back along the stretch just traversed. For each interior $x$ at distance $r$ the new length is $\ell+r+1$. Bit masks exclude precisely those forbidden lengths. The interior of an available stretch has not been used, even if its far endpoint was visited. Continuing the recursion to that endpoint requires it to be unvisited.

Run from `erdos-64/` with Lean 4.19.0, the corresponding built Mathlib, a C++17 compiler and Python 3.

```sh
MATHLIB=/absolute/path/to/mathlib4 ./check-rotations.sh
./replay-rotations.sh fast
./replay-rotations.sh direct
```

The first command rebuilds the proofs, prints the [axiom reports](Rotations.log) and runs positive controls. The others compare all rows against the saved transcripts. Set `JOBS` to change the number of workers and `CXX` to change compiler. [The driver](rotation_orders.py) selects all 166 permitted lengths from 3 through 512. The largest is 341. The two searches use different endpoint and branch orders.

| Search | States | Maximum chords | Survivors |
|---|---:|---:|---:|
| [Compressed](rotation-fast.txt) | 44,025,959 | 11 | 0 |
| [Direct](rotation-direct.txt) | 36,925,893 | 11 | 0 |

Counts are visited states, not isomorphism classes. These executions support `EndpointTest 512`. They depend on the algorithms, implementations and runtime environment. No kernel proof or independently checked refutation certificate of this finite proposition is supplied.

## 7. A limit to this method

The endpoint proposition fails at 577. Start with a decagon on labels 0 through 9 and join the following pairs by paths with distinct fresh internal vertices.

| Ends | Length |
|---|---:|
| 0, 3 | 2 |
| 1, 8 | 30 |
| 2, 5 | 31 |
| 4, 7 | 254 |
| 6, 9 | 255 |

Take the internal vertex 10 of the first path as attachment. [An exhaustive Python check](audit_endpoint.py) finds 53 simple cycles, all permitted, including two Hamiltonian cycles. The 12 Hamiltonian paths from 10 all end on the decagon. Relabelling along either Hamiltonian cycle realizes the required rim. The graph has **567 vertices of degree two**, so it gives no counterexample to Erdős #64.

[The C++ control](rotation_controls.cpp) uses one such labelling and all 32 subsets of its five non-rim edges. Both implementations detect the complete example and find an unfinished endpoint on each proper subset. All 160 sets of chord candidates at missing endpoints agree and retain the required partner. This control uses larger array capacities. Simply raising the cutoff to or beyond 577 cannot work without an additional restriction.
