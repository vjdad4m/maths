# The blue boundary of a PSD forcing component

In positive-semidefinite zero forcing, each component of the white
induced graph has a boundary of adjacent blue vertices. The size of
the boundary cannot increase as a white component survives. To see
this, consider its new blue vertex (z), if any. The parent that
forced (z) had no other neighbor in the old white component, so
the parent leaves the boundary as (z) enters it.

Starting from (s) seeds, this gives every white component at most
(s) blue boundary vertices. Greedy coloring in force order uses
at most (s+1) colors. Also, the last colored vertex in any
nonempty induced subgraph has at most (s) neighbors inside that
subgraph, so degeneracy is at most (s). If the graph is nonempty
and disconnected, each component has at least one seed elsewhere;
in this case even (s) colors suffice.

The Lean proofs give **5456**, **5457**, **5461**, **5464**, and
**5467**. They do not assert planarity from the degeneracy bound.

A separate example disproves **5468–5470**. Start with a (K_6)
and attach six cherries at one vertex. Six PSD seeds in the core
color the six cherry centers in one round and both leaves of each
center in the next. Any power-dominating set must hit all six
cherry triples, because an unseeded pair of leaves cannot be
separated by an ordinary force. Thus PSD forcing is at most power
domination even though the graph contains both a four-clique and
a (K_{3,3}) subgraph.

Finally, on nonempty graphs power domination is positive. Together
with the two-color and clique bounds this proves **5478–5480** and
**5483**.
