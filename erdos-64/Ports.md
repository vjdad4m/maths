# The shortest cycle longer than 512

Under the assumptions in [the endpoint reduction](Ears.md), suppose $H$ has a cycle longer than 512. This section gives a written proof that its order $m$ is at least **1,150**. The existence of such a cycle in a connected $H$ depends on the external endpoint calculation. The deduction here from existence uses no enumeration.

Choose a shortest cycle $C$ longer than 512 and write $n$ for its length. If $n>1024$, the inequality $7n<6m$ suffices. Otherwise the permitted interval gives
$$
n=512+\delta,\qquad 1\le\delta\le170.
$$
All rim distances below are measured by the shorter arc unless specified otherwise.

## 1. Distances and the first layer

A path of length $b$ with distinct ends on $C$, interior disjoint from $C$ and no rim edge, joins points at distance $d$ satisfying
$$
d\le b\quad\text{or}\quad d+b\ge257. \tag{1}
$$
Indeed, for $d>b$, the cycle of length $n-d+b<n$ has length at most 512 by minimality. It must have length strictly less than $1024/3$, so $d+b>512/3$. The interval $[512/3,256]$ is forbidden.

For $b=1,2$ the first alternative is impossible since $d+b\ge5$. Thus every chord spans at least 256 and any two neighbours on $C$ of one outside vertex are at least 255 apart. Three such neighbours would need $n\ge765$. Let $c$ count chords and let $t,s,z$ count outside vertices with two, one and zero neighbours on $C$, respectively. Call the vertices counted by $s$ singles. Then
$$
n=2c+2t+s,\qquad m=n+t+s+z. \tag{2}
$$

## 2. A weighted count of chords and two-edge paths

Use each chord and each two-edge path through a vertex counted by $t$. All are balanced in the sense of [Section 3 of the ear count](Ears.md#3-balanced-ears), since $n-d+b\le512$. They have disjoint endpoints and interiors. There are at most two classes of centres, each of span at most $\delta+3$. Within a class take lifts of the centres in such an interval. Write the endpoints in original units as
$$
x=(c_0-F)/2,\qquad y=(c_0+F)/2
$$
for centre $c_0$, so $F=y-x$ equals $d$ or $n-d$. We have
$$
255\le F\le n-255,\qquad 256\le F\le n-256\ \text{for chords}.
$$
The $x$ and $y$ intervals are separated on the rim. Indeed the variation of $c_0$ is at most 173 and both $F$ and $n-F$ are at least 255, so every $x$ precedes every $y$ and every $y$ precedes every $x+n$.

Order a pair by $x_1<x_2$. If $y_1<y_2$ they cross. The centre distance is $r=(x_2-x_1)+(y_2-y_1)$, with $2\le r\le\delta+3$. Writing $u$ for the sum of their lengths, the two crossing cycles have lengths $r+u$ and $n-r+u$. The latter is at least 511 and cannot lie in $[511,512]$. Thus it is at least $n$ by minimality. Hence $r\le u\le4$. The only permitted $r+u$ is 5, forcing $r=2$, $u=3$. Both endpoint increments are one and both values of $F$ are equal.

Group the paths by $F$. Equal values mean a crossing, so a group has at most one chord and at most one two-edge path. Give these weights 14 and 10 respectively. The possible group weights are 14, 10 and 24. Across distinct groups, the $y$ order is reversed. Any two paths of lengths $i,j$ from groups at distance $g$ in $F$ have the sum of the two end separations equal to $g\ge2$. The two paths and these two rim segments give a cycle of length $g+i+j$.

Sort the groups by $F$. For consecutive weights $u,v$ and gap $g$ we have
$$
\begin{array}{ll}
u+v\le8g+8 & \text{if } g\le3,\\
u+v\le8g-8 & \text{if } g\ge4 .
\end{array} \tag{3}
$$
For $g=2$ only a chord paired with a two-edge path is possible. For $g=3$ both must be chords. Each case produces a pentagon, so consecutive gaps cannot both be small, as the pentagons would share the intervening path. Gap 4 is impossible. Gap 5 requires two single groups of weight 10. Gap 6 excludes a chord in both groups simultaneously. For larger gaps $u+v\le48$ suffices.

There is at most one more small gap than large gaps. Summing (3) on a class of total weight $w$ with extreme weights $u,v$ gives
$$
2w\le8(F_{\max}-F_{\min})+u+v+8.
$$
This includes a singleton. The interval $[256,n-256]$ has width $\delta$. Each extension by one costs eight on the right, but requires that extreme weight to be 10 instead of the possible 24. Hence $2w\le8\delta+56$. Summing over the two possible classes,
$$
14c+10t\le8\delta+56. \tag{4}
$$
[Ports.lean](Ports.lean) checks (3) from the pairwise length tests and proves the sum by induction over an arbitrary row of groups.

## 3. Edges among the singles

Two adjacent singles give a path of length three between their rim neighbours. By (1) and the permitted lengths up to six, its rim distance is either two (a **short** edge) or at least 254 (a **balanced** edge). Write $a,b$ for the numbers of these edges respectively. A short edge gives a pentagon through three rim vertices. Distinct pentagons are disjoint, so $3a\le n$ and two consecutive short edges are impossible.

Two balanced steps bring a rim neighbour back within $\delta+4$ of the start. In fact each moves to within $n/2-254$ of the antipodal point, so the two errors add to at most $n-508$. For two consecutive balanced edges on a simple path of singles the resulting off-rim path has length four. By (1) the rim distance is at most four, and the only permitted cycle length from five through eight is five. The three singles therefore lie on a pentagon. No further edge of the path can immediately precede or follow that pair. A short edge would give another intersecting pentagon, and a balanced edge would make a second balanced pair with a different intersecting pentagon.

A balanced, short, balanced triple is impossible too. A short step contributes two more to the error, so the final rim distance is at most $\delta+6\le176$. The off-rim path now has length five. By (1) the distance is at most five, hence four or five by permission. Its short rim arc gives a 9- or 10-cycle. Replace the middle short edge by the other four sides of its pentagon. The new rim segment is disjoint from the closing arc, since it is within two of a point at least 254 from the start. This gives a 12- or 13-cycle, impossible.

Thus a three-edge simple path among singles must have pattern short, balanced, short, which cannot extend to four edges. Singles have at most two neighbours among themselves and any cycle would have length at least five. Their induced graph is therefore a union of paths on at most four vertices, giving $4(a+b)\le3s$. Counting the two non-rim edges at each single gives
$$
2s\le2(a+b)+t+3z,\qquad 6z\ge s-2t. \tag{5}
$$

## 4. A separate count for small slack

Suppose $\delta\le58$. Split the balanced edges among singles into two matchings by alternating along each path. For either matching add its three-edge paths to the chords and two-edge paths of Section 2. All selected paths are pairwise vertex-disjoint. Each three-edge path is balanced since $d\ge254$. This time use
$$
W\le\delta+4,\qquad R=\delta+5.
$$
The two-class argument still applies. For clarity, $3R<n$ and $6R\le512+3\delta+6$ follow from $\delta\le58$. At centre distance $r>R$ the endpoints alternate as before, and the longer crossing cycle has length $n-r+u\le512$ because $u\le6$. This gives $3r>512+3\delta+6$. It is enough for transitivity and for the exclusion of three classes. The bound on $W$ follows from $d\ge254$.

Each class covers at most $R+W+2\le2\delta+11$ endpoints. For a matching of size $j$ this gives $2c+2t+2j\le4\delta+22$. Averaging over the two matchings gives
$$
2c+2t+b\le4\delta+22. \tag{6}
$$

## 5. Combining the estimates

By (2), (4) and (5),
$$
6m\ge13n-14c-10t\ge13\cdot512+5\delta-56.
$$
For $\delta\ge59$ this gives $m\ge1150$. Otherwise use $3a\le n$ and (6) in the first inequality of (5). Substituting from (2) gives
$$
9m\ge22\cdot512-2\delta-132-18c-12t
\ge22\cdot512-2\delta-132-\tfrac97(8\delta+56).
$$
At $\delta\le58$ this is strictly greater than $9\cdot1149$, as required.

The [Lean count](Ports.lean) takes the geometric and incidence statements as hypotheses in `FirstCount`. [The longest-path proof](Rotations.lean) supplies a shortest cycle above 512 under the endpoint and circumference hypotheses, and `contracted_1150` combines the inputs. The finite endpoint calculation, graph arguments yielding `EarCount` and `FirstCount`, and the triangle contraction remain outside the kernel.
