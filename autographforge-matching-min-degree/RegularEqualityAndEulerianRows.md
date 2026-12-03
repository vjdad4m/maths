# Regular matching equality and minimum-degree rows

In a finite $d$-regular graph with $d>0$, let $M$ be a maximal
matching of size $m$. If its endpoints induce $e$ edges and the
graph has order $n$, then
$$
  2(2d-1)m=nd+2(e-m).
$$
The unmatched vertices are independent, so the edges incident to them
are counted exactly once by their degree sum. The exact defect formula
shows that equality in the regular ratio bound against any matching
occurs if and only if $M$ is induced and the comparison matching is
perfect. In equality, $d$ divides $m$ and $4d-2$ divides $n$.
The sharpness construction and literature attribution are in
[the sharpness note](RegularMaximalSharpFamily.md).

The same bundle resolves seven more AutoGraphForge survivor rows
([5240–5246](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L5240-L5246)):

* **5240:** A nonempty two-forcing set has at least $\delta-1$
  vertices, by considering the first allowed force (or the full seed
  set). The stated equality forces $\delta=3$, impossible when all
  vertex degrees are even. More generally, a $k$-forcing set has
  size at least $\delta+1-k$.
* **5241–5242:** A cubic graph has minimum degree three, which cannot
  be twice any integer. **5243:** Its two-forcing number is twice
  its number of components, so also cannot equal three.
* **5244:** Every cycle of order at least 72 is a counterexample:
  each maximal matching covers all the edges by incidents and hence
  has at least a third as many members as the order.
* **5245–5246:** Subdivide one edge of $K_{11}$. The graph is
  connected and Eulerian, with minimum degree 2, mean degree $28/3$,
  and well-splitting number exactly 9. A balanced remainder has at most
  three vertices; one such remainder consists of the subdivision
  vertex and two non-endpoint vertices of the original clique.

All claims compile in Lean with only the standard axioms.
