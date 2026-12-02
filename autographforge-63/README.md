# AutoGraphForge normalized row 63: Slater versus residue

**Proved for every finite degree sequence with a valid completed Havel–Hakimi trace.** [Normalized line 63](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L63) asserts that Slater number is at most the Havel–Hakimi residue. A residue is specified by its trace terminating in an all-zero multiset, as in the [original residue paper by Favaron, Mahéo and Saclé](https://doi.org/10.1002/jgt.3190150107). This statement checks every valid sorted trace and, more generally, permits any d positive touched entries of degree at most the removed degree d. Existence of traces for graphical sequences is the usual Havel–Hakimi theorem, not an assumption about the inequality.

The harmonic potential ∑ 1/(degree+1) cannot decrease at a step: a touched entry of degree t gains 1/(t(t+1)), at least 1/(d(d+1)), and there are d such entries. At termination its value is the residue. Cauchy–Schwarz then bounds order squared by the residue times the total degree-plus-one sum. The greatest residue-many degree-plus-one weights have at least the global average, so they already pay for the graph's order and satisfy Slater's criterion.

The audited Lean results `SlaterResidue.residue_ge_score` and `normalized_63` pass strict Lean 4.33.1 with only the standard axioms.

## Exact residue on almost-regular and regular graphs

The harmonic-score lower bound itself is the Caro–Wei–residue inequality from [Favaron, Mahéo and Saclé](https://doi.org/10.1002/jgt.3190150107); our file independently verifies it and the subsequent Slater comparison. It also formalizes the exact almost-regular formula: the residue is the least integer at least the harmonic score. When a sorted step decreases only entries of maximum degree, the score is unchanged; when the maximum drops, even degree sum prevents the score from crossing an integer upper bound. The file verifies existence of the compressed almost-regular trace, that it follows the actual sorted reduction, and uniqueness of sorted residues.

For every d-regular graph on n vertices, both the residue and Slater number are exactly **⌈n/(d+1)⌉**. This proves [normalized row 121](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L121) in Lean, formalizing the classical regular residue formula together with the Slater comparison.
