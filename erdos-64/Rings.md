# A short 2-factor forces a power-of-two cycle after triangle expansion

**Theorem.** Let $H$ be a nonempty finite simple cubic graph with a spanning collection of vertex-disjoint cycles, all of length at most **32**. Then some simple cycle of $H$ has length $m$ such that $[2m,3m]$ contains a power of two. In particular the cubic graph obtained by expanding every vertex of $H$ to a triangle has a power-of-two cycle.

There is no bound on the number of cycles in the collection or the order of $H$. This is a written proof. [Lean](Rings.lean) checks the conditional length restrictions, including the argument that reduces arbitrarily long rings to a bounded range. Constructing the ring in the graph and applying the numerical lemmas are on paper. [An independent local audit](audit_rings.py) also checks the chord and short-turn cases.

## Choosing an exit from each cycle

Suppose no such $m$ exists. As in [the triangle argument](ClawFree.md), call a length permitted if its interval contains no power of two. Through 42 the permitted lengths are
$$
5,\quad 9,10,\quad 17,\ldots,21,\quad 33,\ldots,42.
$$
The cycles of the given 2-factor, called rims here, must therefore have lengths $5,9,10,17,18,19,20,21$. Each vertex has one edge off its rim. This edge can be a chord of the same rim or a link to another rim.

For each rim length $n$, prescribe a distance $a$ along the rim as follows.

| $n$ | $a$ | Short contribution $s=1+a$ | Increase $d=n-2a$ |
|---|---:|---:|---:|
| 5 | 1 | 2 | 3 |
| 9 | 1 | 2 | 7 |
| 10 | 1 | 2 | 8 |
| 17 | 5 | 6 | 7 |
| 18 | 4 | 5 | 10 |
| 19, 20, 21 | 1 | 2 | 17, 18, 19 |

**Claim.** From every vertex of a rim, at least one of the two vertices at distance $a$ has an available link to another rim.

A chord at cyclic distance $b\le n/2$ requires both $b+1$ and $n-b+1$ to be permitted. This leaves only $(n,b)=(17,8),(18,9),(20,4),(21,4)$. Each rim has at most one chord.

* On a 17- or 18-cycle rotate and reflect the rim so that two proposed chords are $(0,b)$ and $(j,j+b)$ with $1\le j<b$. They cannot share an endpoint by cubicity. Both $2j+2$ and $n+2-2j$ are cycle lengths, by using the two different pairs of opposite arcs between consecutive chord endpoints. For $n=17$ the first length forces $j=4$ and the second is 11. For $n=18$ the first forces $j=4$ or 8, and the second is 12 or 4.
* On a 20- or 21-cycle each chord gives a pentagon using four rim edges. The pentagons are distinct and disjoint by [Section 4 of the breadth-first argument](ClawFree.md). Shortcutting both turns gives a cycle of length $n-6$, either 14 or 15.

The two vertices at prescribed distance $a$ from a given vertex have mutual cyclic distance $\min(2a,n-2a)$, which in the four cases is $7,8,2,2$ respectively. They cannot be the endpoints of that single possible chord. This proves the claim.

## Obtaining a ring

Start on any rim and take a link. On entering a new rim, choose an exit at prescribed distance from the entrance and follow its link. Stop on first returning to a previously visited rim. The segment between visits gives a ring of $r\ge2$ different rims. The arriving and departing links on its repeated rim are distinct, since otherwise the final step would retrace the preceding link or a rim would have repeated earlier. In particular the ports on that rim are distinct. All other rims in the ring have the prescribed distance between their ports.

Call the repeated rim exceptional. It has short and long contributions $A,B$ satisfying
$$
2\le A\le B\le21,\qquad A\le11,\qquad A+B-2=n
$$
where $n$ is its length. Each contribution includes one outgoing link. Every other rim is ordinary and has contributions $s,s+d$ from the table. Every choice of one contribution per rim yields a **simple cycle** of length equal to the sum. Indeed the rims are disjoint, the ports are distinct on each, and a single simple arc is taken on each rim. All choices must have permitted sums.

For two rims, the four sums are $A+s,A+s+d,B+s,B+s+d$. Checking the six rows and the possible exceptional distances shows that at least one is forbidden. This is the Lean lemma `two_blocks`. The Python audit also checks all 456 pairs of ordinary length and exceptional length and distance.

## Why longer rings cannot work

Let $m$ be the sum of all short contributions and $M$ the sum of all long ones. With at least two ordinary rims we have $4m\le3M$. Indeed every ordinary rim contributes $3d-s\ge7$ to $3M-4m$, and the exceptional rim contributes $3B-4A\ge-11$.

Changing one choice at a time takes $m$ to $M$ in steps of at most 19. If $M>42$ then $M\ge65$ by the interval test. Choose the largest power of two $p\le M$, so $p\ge64$. Since $M$ is permitted, $3M<4p$, hence $m<p$. At any permitted length $w<p$ we have $3w<2p$. Thus $w+19<p$. The steps can never reach $p$, a contradiction. This proves $M\le42$ and then $m\le31$.

Now choose two ordinary rims with parameters $(s,d)$ and $(t,e)$. The sums
$$
m,\qquad m+d,\qquad m+e,\qquad m+d+e
$$
must all be permitted. Checking the table gives $m\ge17$, $s=t=2$, and exactly one of $d,e$ equal to 3. Here is the short check. A base of 5 admits no increment in the table. At 9 or 10, each permitted single increase must be 7, 8 or 10, but two such increases end between 23 and 30. At a base from 17 through 21, only 3 and the increases from 17 through 19 can work. Two increases of 3 end between 23 and 27, and two large increases exceed 42.

There cannot be three ordinary rims, since every pair would need exactly one increase of 3. With exactly two ordinary rims we have $m=A+2+2\le15$, contradicting $m\ge17$. This completes the proof.

## Scope and verification

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-claw.sh` with the pinned Lean and Mathlib toolchain. [The log](ClawFree.log) includes the ring checks.

The hypothesis is the existence of a short 2-factor in the **contracted** graph. A general cubic graph need not have such a factor. The argument does not resolve the unrestricted claw-free cubic case or Erdős #64. No priority claim is made.
