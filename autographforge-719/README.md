# Connected forcing across a graph join

On any finite graph with disconnected complement:

- A zero-forcing set can be made connected by adding at most one vertex. This proves [row 719](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L719) for connected cographs.
- If the graph has minimum degree at least two, connected zero forcing and ordinary zero forcing agree. This proves [row 565](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L565) for connected Eulerian cographs.
- A total zero-forcing set can always be made connected without increasing its size. This proves [row 183](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L183) for connected cographs.

A seed set meeting two complement components already induces a connected graph. Otherwise add an outside vertex. If the seed already forces, the first forcing vertex must see the outside vertex as its only white neighbor. If it also has a blue neighbor, exchange that blue neighbor for the outside vertex, then restore it with one force. A minimum-degree-two condition or a total forcing set supplies the blue neighbor. Lean also verifies that the terminal-set and explicit-round definitions of zero forcing agree.

[Row 879](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L879) holds on the connected bipartite cograph domain. In fact every connected triangle-free cograph is complete bipartite: split along a complement component, and an edge inside either side would make a triangle. Any two-forcing seed has at most two white vertices per side. If both sides have at least two vertices we can leave one white on each side in a connected zero-forcing seed; if a side is a singleton, at most three whites are possible for two-forcing and a universal vertex supplies the needed zero-forcing bound.

[Connected zero forcing has no value on disconnected graphs in GraphCalc](https://graphcalc.readthedocs.io/en/stable/api/graphs/invariants/zero_forcing.html). All four proofs audit to standard Lean axioms only.
