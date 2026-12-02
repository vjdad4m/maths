# Exact cubic edge-cover profiles without a planarity condition

Let G be a connected triangle-free cubic graph. Fix m≥1 and r∈{0,1,2}, and suppose G has n=24m−2+2r vertices. Its minimum edge-cover number is 13m−1+r exactly when it has a separator of the shape in `CubicNearShape.lean`. The bound is attained at every such order by the [previously checked all-orders construction](../autographforge-1142).

The separator S is independent. All deletion components have odd order. Precisely 3m pieces have one boundary edge, with allowable sizes 7, 9 and 11. The other pieces have three boundary edges and size 1 or 5. The quotient has exactly |S|+1−2m edges more than a spanning tree. The base sizes are 7 and 1, respectively. If a₅, a₉, and a₁₁ count components of the indicated orders, the surplus ledger is exact:
```
2 (|S|+1−2m) + 4a₅ + 2a₉ + 4a₁₁ = 2r.
```
In particular:

| Order | Extra quotient edges | Larger pieces |
| --- | --- | --- |
| 24m−2 | 0 | None |
| 24m | 0 | One 9-vertex piece |
| 24m | 1 | None |
| 24m+2 | 0 | One 5-vertex piece, two 9-vertex pieces, or one 11-vertex piece |
| 24m+2 | 1 | One 9-vertex piece |
| 24m+2 | 2 | None |

Every seven-vertex one-exit piece is an edge-subdivided K₃,₃. Every nine-vertex piece belongs to the four previously checked degree-profile types. A five-vertex three-exit piece is K₂,₃, with its exits at the three degree-two vertices. These are possible separator profiles; individual profiles are not asserted to occur at every small m. The theorem concerns minimum edge cover, not the size of an arbitrary edge-cover family.

Build `CubicNearShape` and `CubicNearComplete` in order with Lean 4.33.1. The proof uses the earlier modules in [the planar and cubic edge-cover toolkit](../autographforge-1142). All printed axioms are standard Lean axioms.
