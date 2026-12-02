# AutoGraphForge normalized row 69: power domination versus Roman domination

**Proved for every finite order.** As stated in [normalized row 69](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L69), twice the power-domination number is at most the Roman domination number for every connected nontrivial graph. The Lean proof also covers disconnected graphs without isolated vertices.

The stronger seed-extension theorem starts with any seed set and applies all free forces. If this leaves unobserved vertices, adding an observed vertex adjacent to an unobserved vertex gains at least two observations (otherwise a free force would apply). If the chosen unobserved vertex has no observed neighbor, it and a neighbor can be observed together by seeding one of them. Thus each additional seed costs at most two previously unobserved vertices. A Roman assignment starts with the vertices labeled two as seeds; every initial unobserved vertex has label one, so the number of such labels pays for the extension.

`RomanPower.extend_seeds`, `twice_power_le_roman`, and `normalized_69` pass strict Lean 4.33.1 with only the standard axioms.
