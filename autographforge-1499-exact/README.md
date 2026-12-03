# AutoGraphForge line 1499: radius versus sub-total domination

The [pinned subcubic-tree inequality](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L1499) holds for every nontrivial tree. Lean proves the stronger bound
[
2,operatorname{subtotal}(T)ge operatorname{diam}(T)+1.
]
It also verifies the exact tree-radius formula (operatorname{rad}(T)=lceiloperatorname{diam}(T)/2ceil). In particular, the radius inequality is strict when the diameter is even.

The sum of the positive degree excesses above two is the number of leaves minus two, by the handshake identity. A diameter path contains at most two leaves. Thus any collection of vertices whose degree sum reaches the order must contain at least half the diameter-path order. The tree midpoint proof takes the first meeting point of a geodesic to one diameter endpoint with the diameter path; the two resulting simple paths are geodesics by tree path uniqueness. This generalizes the midpoint proof previously used in the repository for the diameter-four case.

[Midpoint proof](TreeDiameterMidpoint.lean) · [Degree accounting and exact conclusions](TreeSubtotalRadius.lean). Both use only the standard Lean axioms.
