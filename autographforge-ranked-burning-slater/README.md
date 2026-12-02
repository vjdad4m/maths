# The Slater number does not bound the burning number

This gives a single disproof of the equivalent AutoGraphForge ranked entries [16 and 17](https://github.com/JanPastorek/AutoGraphForge/blob/b12f5ef0b2a0ec4874b2dbb18486430bbc236adb/results/audit_top100.tex#L21-L22): the burning number of a connected nontrivial graph need not be at most the Slater number plus one. It is not a pilot-survivor result. The machine-readable audit lists this inequality as a promising class result; this is a disproof of the pinned record, not a claim about later versions.

For any b, put k=b(2b+1), join a (k+2)-clique by one edge to an independent path of k+2 new vertices. Two clique vertices already meet the Slater degree-sum criterion. On the path, b+1 vertices with consecutive spacing 2b+1 cannot be covered by b balls with radii less than b, because no one ball meets two of the marked vertices. Thus even the necessary ball-cover condition for a burning schedule in at most b rounds fails. The numerical Lean wrapper sets b=3, giving a 46-vertex connected counterexample. Since the Slater number stays at most 2, no function of it can bound the burning number.

Independently replayed in Lean 4.33.1 with warnings as errors; the audited results use only `propext`, `Classical.choice`, and `Quot.sound`.

## Earlier result and numbering

The pair of ranked entries 16/17 is the same mathematical claim as normalized survivor row 33, already refuted in [Adam's November 27 Lean proof](https://github.com/vjdad4m/maths/tree/3c7d30114a2ea8d5d41436a28fdfc1ad9cae9878/autographforge-33), which gives a smaller exact witness and also proves unboundedness. This is a separate Lean 4.33.1 certificate, not an additional newly resolved conjecture. [Upstream issue 9](https://github.com/JanPastorek/AutoGraphForge/issues/9) also attributes the unboundedness phenomenon to earlier work by S. Christopher.
