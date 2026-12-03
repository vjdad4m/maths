# A sharp four-point test for fragmentation

Take a finite set with a symmetric weight on each unordered pair. An element can be removed when all its incident weights are no greater than every weight of a pair not involving it. A set is *fragmented* when all its elements can be removed in sequence. With distinct weights, the removal rule is exactly the rule of taking the smallest `n−1` pairs in [MathOverflow 488756](https://mathoverflow.net/questions/488756/conjecture-on-the-preservation-of-unfragmented-sets-under-element-addition): all those pairs must form a star.

The original preservation conjecture has an accepted checked proof on [Left to Solve](https://lefttosolve.com/a/rexmhall09). We include the elementary proof for context: restrict any full deletion order to a subset. Each retained deletion is still legal, since its comparisons are a subset of the old comparisons. Thus if a set is unfragmented, every superset is unfragmented.

## Stronger local criterion

**When different unordered pairs have distinct weights, a set is fragmented if and only if every four-element subset allows a first removal.** Equivalently, a failed deletion process always has a four-element certificate. Four is sharp: make the two lightest edges disjoint on four elements. Every set of at most three elements is fragmented, but this one is not.

For the interesting direction, keep deleting eligible elements until reaching a set with no eligible element. Consider its two lightest edges. If disjoint, their four endpoints already obstruct deletion. Otherwise they share a center `u`, which is the only possible first removal. Let `ab` be the lightest edge outside the star of `u`. Some edge incident with `u` is heavier than `ab`, since `u` cannot be removed.

- If both `ua` and `ub` are lighter than `ab`, keep `u,a,b` and the endpoint of that heavier edge. The two lighter star edges eliminate all candidates except `u`, and `ab` eliminates `u`.
- If exactly one of `ua,ub` is lighter than `ab`, keep `u,a,b` and another endpoint of one of the two lightest star edges. The two light star edges again force `u`, and the heavier of `ua,ub` prevents its removal.
- If neither `ua` nor `ub` is lighter than `ab`, keep `u,a,b` and the other endpoint of the lightest edge. Its edge and `ab` are the two lightest edges in that quartet, and they are disjoint.

The four-point equivalence does not assert anything about how an input with equal weights should break ties. It applies to an input equipped with a fixed strict ranking of all its unordered pairs; a consistent global tie-break gives such a ranking. The hereditary proof itself needs no tie-free assumption.

## Lean proofs

- [Hereditary deletion and irreducible cores](UnfragmentedHereditary.lean)
- [Four-point obstruction theorem](UnfragmentedFourObstruction.lean)
- [Equivalent local test and sharpness](UnfragmentedSmall.lean)

The kernel audits report only `propext`, `Classical.choice`, and `Quot.sound`. No claim of worldwide priority is made for the local criterion.
