# Normalized row 285: diameter and two-rainbow domination

[Exact catalogue row](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L285). On every finite connected graph, any 2-dominating set of size \(s\) satisfies \(\operatorname{diam}+2\le 2s\). This implies the literal GraphCalc single-color two-rainbow bound. The inequality is attained by every odd path.

At level \(i\) from a diametral root let \(a_i\) count selected vertices. Each layer up to the diameter exists. If \(a_i=0\), a vertex of that layer needs two selected neighbors in the adjacent layers. Thus \(a_{i-1}+2a_i+a_{i+1}\ge2\), using zero outside the layer range. Summing gives \(2(\operatorname{diam}+1)\le4s-a_0-a_d\). If the root is selected the endpoint subtraction gives strictness; if not, \(a_1\ge2\), so the inequality at layer 1 itself is strict. Integrality yields the stated bound.

The formalizations and equality cases pass strict Lean 4.33.1 with only the standard axioms. The conventional set-valued rainbow parameter is discussed separately in [Wu, Xing and Zhang, Theorem 8](https://arxiv.org/abs/1005.0988); the catalogue uses single-color labels.
