# Normalized row 285: diameter and two-rainbow domination

[Exact catalogue row](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L285). On every finite connected graph, any 2-dominating set of size \(s\) satisfies \(\operatorname{diam}+2\le 2s\). This implies the literal GraphCalc single-color two-rainbow bound. The inequality is attained by every odd path.

At level \(i\) from a diametral root let \(a_i\) count selected vertices. Each layer up to the diameter exists. If \(a_i=0\), a vertex of that layer needs two selected neighbors in the adjacent layers. Thus \(a_{i-1}+2a_i+a_{i+1}\ge2\), using zero outside the layer range. Summing gives \(2(\operatorname{diam}+1)\le4s-a_0-a_d\). If the root is selected the endpoint subtraction gives strictness; if not, \(a_1\ge2\), so the inequality at layer 1 itself is strict. Integrality yields the stated bound.

The formalizations and equality cases pass strict Lean 4.33.1 with only the standard axioms. The catalogue uses single-color labels; see below for the conventional definition.

## Weighted version and equality profile

The same proof works for arbitrary nonnegative integer vertex weights, not just 0/1 selection: each zero-weight vertex must see at least two units in its open neighborhood. In particular it applies to Italian (Roman \(\{2\}\)) domination and to conventional set-valued 2-rainbow domination, where one vertex can carry both colors. This gives \(\gamma_{r2}\ge\lceil(d+2)/2\rceil\) for conventional rainbow domination, a stronger general bound than the one in [Wu and Jafari Rad, Theorem 8](https://arxiv.org/abs/1005.0988). No priority claim is made. Every odd path also attains the Italian bound.

If \(d\ge4\) and the label weight satisfies \(2w=d+2\), then from **either endpoint of any diametral pair** each even distance layer has total weight exactly one, and each odd layer has weight zero. At equality the two boundary weights plus the summed excess of the layer inequalities can only be two. If a boundary weight vanishes, its adjacent layer contributes excess at least two; that would force both boundaries to vanish, giving two distinct such excesses. So both boundary weights equal one, every layer inequality is tight, and the recurrence gives the alternating profile. This is a necessary equality profile, not asserted here as a graph-class characterization.
