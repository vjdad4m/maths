# Normalized rows 604 and 218: total domination and saturation

[Row 604](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L604) holds: the minimum size \(\mu^*\) of a maximal matching in a nontrivial tree satisfies \(\mu^*+1\le\gamma_t\). More generally any finite graph without isolates satisfies \(\mu^*+|V|\le |E|+\gamma_t\).

Given a total dominating set \(D\), there are at least \(|V|-|D|\) distinct edges crossing between \(D\) and its complement: choose one such edge for each vertex outside \(D\). The noncrossing edges dominate all graph edges because each vertex in \(D\) has a neighbor in \(D\). The proof constructs a maximal matching no larger than this edge-dominating set.

The elementary companion [row 218](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L218) holds on the defined domain, graphs without isolates: the endpoints of any maximal matching form a total dominating set, so \(\gamma_t\le2\mu^*\). Both results and the general auxiliary matching theorem pass strict Lean 4.33.1 with only the standard axioms.
