# Normalized row 489: zero forcing from vertex covers

[Row 489](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L489) is a known theorem: see [Computer assisted discovery: Zero forcing vs vertex cover](https://arxiv.org/abs/2209.04552). This is an independent Lean formalization, not a discovery claim.

Let `I` be the independent complement of a cover. Assume each support outside `I` has at most two neighbors in `I`. (Claw-freeness suffices.) Give two vertices of `I` an auxiliary link whenever they are exactly the two neighbors in `I` of some support. The original cover forces precisely when each auxiliary component on `I` has a support with just one neighbor in `I`. If a component has no such support but has a nonisolated vertex, swap one of its link supports out of the seed set and one incident vertex into it. The swapped vertex can force back its support immediately, then the whole auxiliary component is reached. Swaps in distinct auxiliary components do not interfere. Hence if `I` has no isolates, the final seed set has exactly the original cover's size and forces the graph.

Check `CoverForcing.lean` with Lean 4.33.1 and this repository's pinned Mathlib. All three printed declarations use only standard Lean axioms.
