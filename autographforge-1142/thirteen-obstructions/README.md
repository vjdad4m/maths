# Checked nonplanar thirteen-vertex candidates

These independent Lean files certify explicit subdivisions of K₃,₃ in 152 candidate graph types. Each file checks all its paths, including disjointness for independent edges, and concludes that its graph cannot have an independent-edge drawing. This advances only the *exclusion* half of the classification: it does not assert that the candidates listed here exhaust the search or that the eleven verified planar examples form a complete list.

Build each file against the existing `K33SubdivisionParity` module. The proof of `excluded` in each file has only standard Lean axioms.
