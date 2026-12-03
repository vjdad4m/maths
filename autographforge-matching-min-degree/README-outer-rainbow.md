# Outer-connected domination and singleton rainbow labels

For a subcubic graph and an outer-connected dominating set (D),
each of the at most (3|D|) outside vertices is adjacent to (D)
and has at most two neighbors outside. The connected complement has
a spanning path: a longest path cannot have an edge leading outside
from either endpoint (it would extend) or from an internal vertex
(its two path neighbors exhaust its degree). Consecutive triples on
that path give a dominating set of size at most (|D|) in the complement.
Assign one rainbow color to (D) and the other to those path centers.
This proves (gamma_{r2}le 2gamma_{m oc}), settling **5348**.

The natural three-color affine analogue in **5336–5337** is false.
Use six diamonds ((K_4) minus an edge), linked in a cyclic chain via
their degree-two vertices. The resulting 24-vertex graph is cubic.
One degree-three vertex per diamond dominates it; its complement is
an 18-cycle, so (gamma_{m oc}le6). Each pair of consecutive
diamonds contains at most three independent vertices. Blank vertices
in a singleton three-rainbow labeling of a cubic graph must be
independent, as each needs three distinctly colored neighbors. Thus
at least 15 vertices are colored, exceeding (2cdot 6+2=14).

These statements use singleton labels, as in the pinned catalogue.
