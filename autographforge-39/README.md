# AutoGraphForge normalized rows 34 and 39: burning upper bounds

The Lean file formalizes two classical bounds from [Bonato, Janssen and Roshanbin, How to burn a graph](https://arxiv.org/abs/1507.06524), Lemmas 12 and 14:

- [Row 34](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L34): burning ≤ radius + 1 whenever radius is finite. A center ignited first already covers the graph.
- [Row 39](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L39): burning ≤ domination + 1, including disconnected graphs with infinite separation between components. Put each dominating vertex into a slot of radius at least one, reserving one final slot.

These are Lean formalizations, not novelty claims. Both literal comparisons pass strict Lean 4.33.1 with only the standard axioms.
