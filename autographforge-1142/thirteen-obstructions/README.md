# Checked nonplanar thirteen-vertex candidates

These independent Lean files certify explicit subdivisions of K₃,₃ in 152 candidate graph types. Each file checks all its paths, including disjointness for independent edges, and concludes that its graph cannot have an independent-edge drawing. These files provide the exclusion half of the [complete classification](../THIRTEEN-PORT.md). The separate board proof establishes exhaustiveness.

Build each file against the existing `K33SubdivisionParity` module. The proof of `excluded` in each file has only standard Lean axioms.
