# Correcting a cycle length with triangles

This is a written extension of the [path argument](PathBlocks.md) to some graphs of girth three. Lean checks the length adjustment and scale arithmetic. The graph and probability arguments here remain on paper.

Let $H$ be a nonempty finite simple cubic graph of girth greater than 1024. Mark a subset $A$ of its vertices. Replace each marked vertex by a triangle, assigning its three edges of $H$ to three distinct ports in any order. Keep the unmarked vertices. Call the resulting cubic graph $G$.

> If every simple path in $H$ on 50 vertices contains a mark, then $G$ has a simple cycle of power-of-two length.

We will only need a probabilistic version of the hypothesis. From each vertex of $H$ start a uniform nonbacktracking walk. Among positions 1 through 200 it must have at least four marks with probability at least $1-10^{-7}$. The deterministic hypothesis suffices by splitting the 200 positions into four groups. All these segments are simple by girth.

The issue is that a cycle in $H$ generally becomes longer in $G$. A cycle with $h$ marked vertices gains between $h$ and $2h$ edges, and the number of marks on a proposed cycle can vary. We choose paths of variable length in $H$ so that every retained path contributes exactly 512 edges to the final lift, including its endpoint charges.

## 1. Sampling blocks of equal cost

Give an unmarked vertex width 1 and a marked vertex width $5/2$. Write $\ell_x$ for the width. Follow a uniform nonbacktracking walk $x=x_0,x_1,\ldots$ in $H$. Lay consecutive half-open intervals of these widths along a line in the order visited. Choose a uniform point in the first interval. Move it 512 units to the right and stop at the vertex $y=x_n$ whose interval contains it.

For a given path to $y$, let $h$ be its number of marked interior vertices and $e$ its number of marked endpoints. The distance between the interval centers is

$$d=n+\tfrac32 h+\tfrac34 e.$$

The path has positive sampling probability exactly when $|512-d|<1+3e/4$. The overlap length is unchanged when we reverse the path, by reflection. The sampling probability times $\ell_x$ equals this length times $1/(3\cdot 2^{n-1})$. Thus the masses are reversible. The first edge is uniform.

The inequalities imply $204\le n\le512$, using $h\le n-1$ and $e\le2$. Discard paths with $h<4$, at probability cost at most $10^{-7}$ at each starting vertex. This rule respects reversal. For every retained path,

$$n+h+e\le512\le n+2h+e.$$

Indeed $512-(n+h+e)>h/2-1-e\ge-1$ and $512-(n+2h+e)<1-h/2+e/2\le0$. The needed extra amount $j=512-(n+h+e)$ is an integer between zero and $h$.

In a simple cycle made of such paths, at each marked join use the two-edge route through the triangle, assigning one unit of cost to each incident path. At marked interior vertices use the two-edge route at any $j$ of them and the one-edge route at the others. This realizes 512 per path. Simplicity in $H$ guarantees distinct ports at each traversal and disjoint sets of vertices for different traversals, so this gives a simple cycle in $G$.

## 2. Iterating despite the variable lengths

Suppose $G$ has no power-of-two cycle. Use the paths just obtained as the initial blocks of [PathBlocks](PathBlocks.md), with $r=512$, $a=9$, $d=2$, $D=4$ and $p=160$. Here $d$ is the degree parameter of the iteration, independent of the distance notation in section 1. The following details justify the changes to the iteration.

1. Each block is simple. Blocks with distinct first edges from the same vertex cannot intersect again and there is at most one path of length at most 512 to a specified endpoint. This uses the girth of $H$. After renormalizing, the largest endpoint probability is at most $2/(3\cdot 2^{203})\le2^{-160}$. The first-edge error is at most $2\cdot10^{-7}$ and the second error vanishes.
2. Use initial masses $\ell_x$ times the retained probabilities. Throughout the iteration the masses are at least $1/2$ and at most $5/2$ by the loss budget. Their ratio is at most $5<2D$. The accumulated errors stay below $10^{-5}$. Section 2 of PathBlocks uses the three first-edge choices in $H$. The returns and eigenvalue argument in section 3 uses the mass ratio and does not depend on equality of block lengths.
3. At scale $r$, each block has at most $r$ edges in $H$. For each vertex $z$ the total mass of **all occurrences** of $z$ in a stationary block is at most $2r\cdot(5/2)$. At the first scale each fixed position has mass at most $5/2$, by domination by the walk without stopping, started with constant mass $5/2$ per vertex. A chain of $s$ blocks multiplies the all-occurrences bound by at most $s$, by stationarity. Discarding proposals only decreases unnormalized mass. This proves the claimed bound at $R=rs$.
4. To apply the cuts, a fixed block boundary still has stationary mass at most $5/2$ per vertex. For a comparison of two marked blocks, fix the entire first chain and sum over at most $2r$ positions of its marked block. For each of these, the second chain with free start costs at most $2r\cdot(5/2)/\min\pi\le 2r\cdot2D$ **summed over all positions** of its marked block, by item 3. Thus the product of the two position counts in sections 4 and 5 of PathBlocks is bounded by $(2r)^2$, precisely the bound used there. This works also after a reset. The same proof gives (2) and (3) there.
5. Keep the decomposition into initial paths as part of the block. The trace argument uses only that a simple cyclic concatenation of $s$ current blocks is forbidden. Such a concatenation would consist of $rs/512$ initial paths, giving a simple cycle of length $rs$ in $G$ by section 1. This is a power of two. At each step the induction preserves the cost $r$ and the upper bound $r$ on the number of quotient edges.

The [scale calculation](PathBlocks.lean) includes the exceptional initial values $(a,d,p)=(9,2,160)$. After the first step $a\ge21$ and the ordinary recurrence applies. The number of initial paths in a retained block tends to infinity, contrary to simplicity in the finite graph $H$. This proves the assertion.

## Scope

The argument permits adjacent unmarked vertices and arbitrary port orders. It does not cover arbitrary distributions of triangles or a quotient containing many short cycles. Run `MATHLIB=/absolute/path/to/mathlib4 ./check-blocks.sh` in this directory to reproduce the numerical checks, including `Erdos64.Blocks.triangle_lift`.
