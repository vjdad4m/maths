# A sink-count criterion for DAG reconstruction

Let a sink be active if it has an incoming arc. Call a vertex critical
if a vertex of exactly one smaller outdegree exists. Count all arcs
from critical vertices to sinks, with multiplicity. If this count is
smaller than the number of active sinks, the DAG is reconstructible
from its full vertex-deletion deck on at least four vertices, even
against an arbitrary comparison digraph.

Indeed, those arcs can touch at most as many sinks as there are arcs.
An untouched active sink has no in-neighbor whose outdegree can drop
into the degree class of a non-neighbor when the sink is deleted. This
is the separated-sink condition, so the existing reconstruction theorem
applies.

If no two **positive** outdegrees are consecutive, only outdegree-one
vertices can be critical. This gives a simpler sufficient condition:
more active sinks than vertices of outdegree one. It imposes no
restriction on the height of the DAG, and allows repeated outdegrees.

A checked nine-vertex example has outdegrees 0, 1, 2, 3, 5 and a
three-arc directed path. Only three of the arcs entering sinks originate
at critical vertices, and all five sinks are active. Thus the general
criterion applies even when the previous no-consecutive-outdegrees
condition fails.

`DagSinkBudget.lean` checks the counting argument, both reconstruction
statements, and the example with only the standard axioms.
