# Sharp diameter bound for triangle-free graphs with outer-connected domination

A finite connected triangle-free graph that has an outer-connected dominating set of minimum size `γ_oc` satisfies

**diam(G) ≤ 2γ_oc(G) − 1.**

For every positive integer `k`, equality occurs in a connected triangle-free graph with `γ_oc=k`. Thus the exact maximum diameter at fixed outer-connected domination number is `2k−1`. This replaces the false AutoGraphForge #1760 bound `diam≤γ_oc+2`.

## Why the bound holds

Fix an outer-connected dominating set `S` and pick a diameter endpoint `s`. Label each vertex by its distance from `s`. Every edge changes the label by at most one. Let `a,b` be the smallest and largest labels outside `S`, and put `L=diam(G)`.

For each integer `j` with `a<j≤b`, there is an edge in the connected complement crossing from label `j−1` to label `j`. Its endpoints need **different** neighbors in `S`; a common neighbor would create a triangle. Both neighbors have labels in the four-slot window from `j−2` through `j+1`. At the two boundary indices `j=a,b+1` demand one neighbor each, provided by domination of vertices at labels `a,b`.

This demands at least `2(b−a)+2` incidences between dominators and windows. Each member of `S` belongs to at most four windows, or at most two if its label is outside `[a,b]`. Every label below `a` or above `b` up to `L` is occupied by a distinct member of `S`, since a shortest diameter path passes through every label. There are at least `a+(L−b)` such members, so

`2(b−a)+2 ≤ 4|S|−2(a+L−b)`.

Rearranging proves `L+1≤2|S|`.

## Equality examples

Use an outside path with successive heights, and add `k` independent centers. Each outside vertex attaches to exactly one center whose height differs by at most one. The center assignments are distinct at neighboring path vertices. Thus the graph is triangle-free and the centers are outer-connected dominating. Moreover, their closed neighborhoods are pairwise disjoint, so no dominating set is smaller. The vertices at minimum and maximum heights are at distance at least the height difference, `2k−1`.

For explicit labels, number the centers from `0` to `k−1`. Center `i` has height `2i+((i+k) mod 2)`. The outside path covers every height `t` from 0 (odd `k`) or 1 (even `k`) through `2k−2`.

- If `k` is odd, the owner of height `t` is `2 floor(t/4) + (t mod 2)`.
- If `k` is even, the owner is `2 floor((t+2)/4) + ((t+2) mod 2) − 1`.

Each center has an owner-assigned vertex in the path. At odd `k` the smallest-height endpoint is the first path vertex; at even `k` it is the first center. The largest-height endpoint is always the last center.

## Smallest equality graphs

At fixed outer-connected domination number `k`, the least order of a graph with diameter `2k−1` is **`3k−2` for even `k`** and **`3k−1` for odd `k`**. The displayed constructions have exactly those orders.

For the lower bound, equality in window counting leaves no room for a dominator at a label more than one step beyond the outside interval: that vertex contributes only one window rather than two. Thus `a≤1` and `L−b≤1`. The complement contains at least one vertex at each label between `a` and `b`, so the total order is at least `3k−2`.

For odd `k=2m+1`, both endpoint labels cannot be absent from the complement. Otherwise `a=1`, `b=L−1`, and `L=4m+1`. The `m` windows at indices 3, 7, …, `4m−1` are disjoint, each needs two dominators, and none contains the label of either diameter endpoint. This needs at least `2m` dominators apart from the endpoints, but there are only `k−2=2m−1`. Hence the complement contains at least one more layer, yielding order at least `3k−1`. The case `k=1` is the single edge.

The same minimum-order graphs are **bipartite and subcubic**. Color the outside path by height parity and each center by the opposite parity of its attached outside vertices. Every outside vertex has at most two path neighbors and one center; each center has at most two outside neighbors. Thus both sharp bounds stay exact even under these two restrictions.

## Lean

[Window counting](OuterLayerCounting.lean) · [Universal upper bound](OuterDiameterUpper.lean) · [Equality witness arithmetic](TightOuterLabels.lean) · [Exact equality for every positive k](TightOuterDiameter.lean) · [Smallest equality witnesses](TightOuterOrder.lean) · [Bipartite and subcubic witnesses](TightOuterBipartite.lean)

All theorem audits use only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
