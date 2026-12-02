# Connected zero forcing on planar graphs with disconnected complement

[Normalized row 1122](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1122) holds: for a planar cograph, connected zero forcing is at most the maximum degree whenever the parameter is defined. [GraphCalc's definition](https://graphcalc.readthedocs.io/en/stable/api/graphs/invariants/zero_forcing.html) returns no connected zero-forcing value on disconnected graphs.

The stronger theorem drops the cograph hypothesis: a finite planar graph whose complement is disconnected has a connected zero-forcing set no larger than its maximum degree. If there is a universal vertex, leave one vertex white. Otherwise a two-vertex complement component gives a vertex adjacent to everything except its partner; leave that partner and one vertex from another component white. In every remaining case two complement components containing three vertices each give a K₃,₃ obstruction.

`K33SubdivisionParity.no_drawing` is a reusable Lean proof of the obstruction for arbitrary polygonal subdivisions: interior path terms telescope, and only the eighteen abstract pairs of independent edges need to be counted. This proof uses neither externally asserted planarity theorems nor a solver certificate. It reuses the [horizontal crossing-parity equations](../autographforge-1142/NINE-POINT.md).

Planarity cannot simply be dropped: the connected zero-forcing number of K₃,₃ is 4, while its maximum degree is 3. More generally the checked value for K_{p,q}, with p,q at least two, is p+q−2. Two same-side white vertices cannot both be forced, and leaving exactly one vertex white per side suffices.

`Normalized1122.lean` applies the cograph complement decomposition from `OuterConnected`. All final statements audit to standard Lean axioms only.
