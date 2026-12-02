# Normalized row 590: claw-free saturation versus harmonic index

[Exact source row](https://github.com/JanPastorek/AutoGraphForge/blob/4d1a8afc99447cacd2328cca20e47b6493e8dbc5/results/survivors_by_touch_normalised.txt#L590) is false even with an unbounded gap. Replace each vertex of \(P_3\) with a clique of odd size \(q\), completely joining consecutive cliques. The graph is connected, and its independence number is at most 2, so it is claw-free. All maximal matchings leave at most two vertices unmatched; parity forces exactly one, so saturation is \((3q-1)/2\).

Summing the harmonic index by clique block gives \(3q/2-H=q^4/((3q-1)(2q-1)(5q-2))\). Thus saturation minus harmonic index grows linearly. At \(q=15\), the graph has 45 vertices, saturation 22, and harmonic index \(2045205/93148<22\). The exact formulas and the unbounded family pass strict Lean 4.33.1.

The unrestricted TxGraffiti conjecture was already refuted by [Bıyıkoğlu](https://doi.org/10.46793/match.96-3.28425), with further [bounds and examples by Gupta](https://arxiv.org/abs/2606.15761). This result addresses the separate claw-free restriction in the pinned catalogue; it is not a priority claim on the unrestricted result.

## General amplification

For **every finite connected nonregular graph** on \(n\) vertices, replacing vertices by cliques of size \(q\) yields connected blow-ups with saturation minus harmonic index at least \(q/(8n^3)-n/2\). The defect \(|V|/2-H\) is a sum of nonnegative terms from degree differences, and just one unequal-degree edge of the base gives a linear contribution. Every maximal matching of the blow-up leaves at most \(n\) vertices unmatched. The general amplification is Lean-checked; it is a strengthening, not a separate catalogue entry.
