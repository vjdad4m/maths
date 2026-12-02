# Bridges at the next two planar extremal orders

Here the **quotient** means the graph obtained by contracting the components left by the extremal cut while retaining the cut vertices. All of the following hold for the respective minimum edge-cover extremizers identified in the [planar equality proofs](../autographforge-1142).

- At order `30m`, a tree quotient gives exactly `6m−3` bridges. A one-cycle quotient gives `6m` minus the length of its cycle.
- At order `30m+2`, a tree quotient still gives exactly `6m−3` bridges, even in the branch with a five-vertex three-exit piece. The one- and two-cycle cases give `3|S|` minus the number of quotient edges on cycles (a shared edge is subtracted only once).
- A one-exit piece with an internal bridge needs at least 15 vertices in the planar triangle-free cubic setting, or at least 13 vertices in the unrestricted triangle-free cubic setting. The split creates a smaller one-exit piece and a two-exit piece with at least six vertices. Thus all the possible one-exit pieces at these orders are internally bridge-free, even without enumerating the thirteen-vertex types. The five-vertex piece is also bridge-free, since it is `K₂,₃`.

The general auxiliary theorems characterize bridges lifted through graph contraction and identify nonbridges with the union of fundamental cycles relative to a spanning tree. The latter handles overlapping cycles without double subtraction. The Lean proofs are checked with standard axioms only.

After `ExtremalBridgeCounts`, build `BridgeQuotientExact`, `ShortLeafBridges`, `UnicyclicBridgeFormula`, `FundamentalCycles`, `RepeatedLifts`, `PlanarSecondBridges`, `PlanarThirdBridges` and `FivePortBridges` in that order. The latter modules also use the existing planar order and cycle-rank files.
