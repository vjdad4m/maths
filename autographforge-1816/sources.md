# Sources

- [AutoGraphForge normalized survivor row 1818](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1818).
- [Pinned numeric missing-value handling](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/pipeline/invariants_graphcalc.py#L57-L76) and [separate diameter wrapper](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/graphs/invariants.py#L269-L286).
- The cograph structure module ports the prior [Graffiti.pc #137 structural excerpt](../autographforge-cograph/Proof137.lean) to Lean 4.33.1. The residue definition is adapted from [Graffiti.pc #324](../graffiti-324/Proof324.lean), with insertion sort for kernel reduction and a checked equivalence to the previous merge sort.
