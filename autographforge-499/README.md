# Normalized row 499: subcubic chordal independence

[Exact source row](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L499). On every finite chordal subcubic graph the independence number is at most the minimum size of a 2-dominating set, hence at most the single-color-per-vertex 2-rainbow domination number as implemented by GraphCalc.

The proof uses the equivalent perfect-elimination-order characterization of chordal graphs. Remove balanced support neighborhoods; in the remaining core the support vertices induce a matching, and no support edge has two common independent neighbors. The ordering injects independent vertices that have two forward support edges into supports with zero forward independent edges. Counting gives the inequality.

Run `lean ChordalIndependence.lean` with Mathlib and Lean 4.33.1. Both final theorems use only the standard axioms.
