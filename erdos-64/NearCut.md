# A cubic graph with one internal edge on each side

**Written result.** A smallest counterexample to Erdős–Gyárfás, taken among **all** graphs in the problem, cannot be cubic with a partition into two equal parts each inducing just one edge. The proof below uses two successive projections. It does not assert the conjecture for this class in isolation, since the smaller graph need not have this form.

[NearCut.lean](NearCut.lean) checks the cut expansion, the color restriction, the validity of iterating the projection and two counting steps. The component and pairing argument below is a written proof. It builds on the [two-branch lemma and its sources](TwoBranches.md). No priority claim is made.

## 1. A parity constraint on a cut

Assume a smallest counterexample exists. Let disjoint sets $U,B$ satisfy the following conditions. Each column $x\in U$ has exactly three neighbors in $B$, and each row in $B$ has at most three neighbors in $U$. For $L\subseteq U$, let $\sigma(L)$ be the rows with an odd number of neighbors in $L$. Addition of sets means symmetric difference.

For nonempty $L$, $|\sigma(L)|\ge2$. Indeed a singleton has three odd rows. With two or more columns, if just one row is odd, delete one incidence there. Now every row has zero or two contacts and all columns except possibly one retain three. This contradicts the two-branch lemma, which also covers the case of no odd row. In particular $\sigma$ is injective. Also $\sigma(L)$ cannot consist of two neighbors of one column, since toggling that column would give a singleton syndrome.

Delete any two coordinates belonging to the same column. The resulting map is still injective. Thus for nonempty $U$,
$$|B|\ge |U|+2.$$
In particular any nonempty independent set in a cubic smallest counterexample has at least two more neighbors than vertices. See `Cut.drop_pair`, `Cut.gap` and `independent_gap`.

Suppose $|B|=|U|+2$. The quotient of the binary vector space of rows by the image of $\sigma$ has dimension two. Color each row by the class of its unit vector. Each color is nonzero, and each column sees all three nonzero colors, since equality of two colors would give a two-row syndrome within the column. **A subset of rows is a syndrome exactly when its colors sum to zero** in this two-dimensional space. In particular every syndrome supported on a prescribed pair of differently colored rows is empty. Lean constructs the colors by solving for all coordinates outside the deleted pair and keeping the two residual bits.

If every row has ambient degree at most three, the two contacts of any outside column with exactly two neighbors in $B$ must also have different colors. Otherwise a subset of $U$ has precisely that pair as its syndrome. Add the outside column to that subset. All row counts are even and at most three, with only the added column short of three contacts. This again contradicts the two-branch lemma. See `Cut.no_extra_pair` and `Cut.rainbow`.

## 2. The two colorings

Write the two parts as $A,B$, each of size $m$, with exceptional edges $\alpha\beta$ in $A$ and $\gamma\delta$ in $B$. We have $m\ge3$, since $m=2$ gives a square. Call all other vertices intact. Color $B$ by using the intact vertices of $A$ as columns. Color $A$ similarly by interchanging the sides. The two palettes can be named independently. Every intact vertex sees all three colors across the cut. An exceptional vertex sees two different colors and **misses** the third. This is the setting of `one_inside_colors`.

For a color $i$ on $A$, let $n_i$ be its size, $e_i$ the number of exceptional vertices it contains, and $d_i$ the number of exceptional vertices of $B$ missing it. Then
$$3n_i+d_i=m+e_i,\qquad \sum_i e_i=\sum_i d_i=2.$$
The identical rule holds on $B$. Write $m=3k+r$. Up to permuting the colors on each side the possibilities are as follows.

| $r$ | Sizes | Exceptional counts $e$ | Missing counts $d$ |
|---|---|---|---|
| 0 | $k,k,k$ | $1,1,0$ | $1,1,0$ |
| 1 | $k,k,k+1$ | $0,0,2$ | $1,1,0$ |
| 2 | $k+1,k+1,k$ | $1,1,0$ | $0,0,2$ |

Indeed $e_i-d_i$ is between $-2$ and $2$ and is congruent to $-r$ modulo three. Use the two sums above. For $r=0$ one further possibility has $e=d=(2,0,0)$. Then the union of the other two classes consists entirely of intact vertices and every row sees two of them. This is a forbidden nonempty zero syndrome. The arithmetic per color is `color_counts`.

## 3. A second projection by pairing

Choose one color class $S$ on $A$ and put $X=A\setminus S$. Call a vertex of $B$ a terminal if it touches $S$. Each terminal has exactly one owner in $S$. All intact vertices of $B$ are terminals. Make a graph $H$ on $X$ by representing each intact terminal by the edge joining its two neighbors in $X$. The endpoints have different colors. Each exceptional terminal has only one neighbor in $X$. Attach it there as a single incidence, called a stub. Stubs count toward terminal totals but do not connect components. Ignore exceptional vertices of $B$ that are not terminals.

We want to pair terminals sharing a vertex of $X$. In each connected component of $H$, assign each edge to one endpoint and each stub to its only endpoint. All counts can be made even except possibly one if the total is odd. Assign the edges off a spanning tree first, then work up from the leaves, assigning the parent edge to the child exactly when needed for even parity there. Since each vertex receives at most three terminals, this pairs all terminals except possibly one. In an odd component we can specify which terminal is left over if it is a stub or a nonbridge edge. Omit that terminal first, then apply the even construction to the connected remainder.

If all but at most one owner have three paired terminals each, we are done. For each pair $b,c$ assigned to $x$, use the four-edge path
$$\operatorname{owner}(b),\,b,\,x,\,c,\,\operatorname{owner}(c).$$
The internal vertices of these paths are all different, since each terminal and each middle vertex is used at most once. Equal owners give a square. Parallel paths give a simple 8-cycle. Otherwise this is precisely a double projection. Retain only the path edges, project onto $A$ and then onto $S$. Each pair provides a middle vertex of projected degree two into $S$. The two-branch conclusion at the second level is impossible by `two_layers`. For $|S|=1$ in the choices below there are at least two paired terminals and hence a square already.

For any component $K\subseteq X$, its row syndrome in $B$ is supported on $\{\gamma,\delta\}$, since each intact terminal joins two members of one component. Sum the colors of this syndrome. It equals the sum of the colors missed by exceptional vertices of $A$ in $K$, because intact columns contribute zero and a pair of distinct colors sums to the third. If $K$ contains no exceptional vertex, its syndrome must be nonempty by injectivity on intact columns.

## 4. Choosing the class

**Remainder 2.** The two exceptional rows have different colors, so every component contains an exceptional vertex of $A$. For odd $k$ choose the size-$k$ class. All its members are intact. There are at most two components and $3k$ terminals, so exactly one component has an odd total. One unused terminal is harmless. For even $k$ choose a size-$(k+1)$ class. It contains one exceptional vertex. The other exceptional vertex must belong to every component, so $H$ is connected. All $m=3k+2$ vertices of $B$ are terminals, an even total. Pair them all. The exceptional owner alone has just two contacts.

**Remainder 1.** Try either size-$k$ class. No component can contain just one exceptional vertex of $A$. Its missed color would be one of the two small colors on $B$, whereas the sum from $\gamma,\delta$ is zero or the large color. If $H$ is disconnected, a component without exceptional vertices has syndrome exactly $\{\gamma,\delta\}$. By injectivity on intact columns this subset of $A$ is unique, independently of the chosen class. If both choices disconnected $H$, this same subset would avoid both small classes, so it would be monochromatic. But each of its vertices is intact and has at least one intact neighbor in $B$. That terminal gives an edge within the component joining different colors, a contradiction. Choose the connected option and leave at most one terminal unused.

**Remainder 0.** Choose the class without exceptional vertices. All rows are terminals. Since $\gamma,\delta$ have different colors, each component contains an exceptional vertex of $A$. If there is only one component, or if at most one has odd total, we are done. Suppose there are two odd components $K,L$. Each contains one exceptional vertex and one stub. Indeed the missed color of the exceptional vertex in each component is nonzero, so each needs at least one stub. Name their stub colors $p,q$ respectively, with remaining color $r$. The exceptional vertex in $K$ misses $p$, and the one in $L$ misses $q$.

Every bridge of $K$ has color $p$. On deleting that bridge, the side without the exceptional vertex is a nonempty intact subset with syndrome consisting of the bridge terminal and possibly the stub. The singleton syndrome is impossible, and a pair must have equal colors. Similarly every bridge of $L$ has color $q$.

If no owner has terminals in both components, restrict to the owners in one component and pair just there. Otherwise it suffices to find a mixed owner with a nonbridge or stub in **each** component. We may leave those two terminals unused, both at that one owner.

Suppose no such mixed owner exists. Its terminals on at least one side are all bridges. Since the owner sees three different colors, that side has just one terminal, of color $p$ if in $K$ or $q$ if in $L$. Let $P,Q,R$ be the sets of owners whose $p,q,r$ terminal respectively lies in $K$. This restriction says $Q\subseteq R\subseteq P$. Yet each color has exactly $|K|/2$ terminals there. Counting incidences from $K$, color $p$ is missing once but has one stub counted only once, and the other colors have no missing contacts or stubs. Therefore $P=Q=R$ by `no_split`, contradicting the existence of a mixed owner. This finishes the pairing argument.

## 5. Checks and limits

Run `MATHLIB=/absolute/path/to/mathlib4 ./check-core.sh`. See [CoreProfile.log](CoreProfile.log) for axiom checks and [the control audit](ProjectionControls.md) for an example on 54 vertices that defeats the first projection and yields a simple 16-cycle with the second. The full graph argument in sections 2–4 has not been checked in Lean. The construction uses both internal edges in an essential way. General nonbipartite cubic graphs and the general minimum-degree problem remain open.
