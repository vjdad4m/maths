# Two twelve-point omission profiles with one peripheral point

These Lean theorems prove two cases of [MathOverflow 490051](https://mathoverflow.net/questions/490051).
In each case a union-closed family has a point where the total cardinality
of members containing it is at least the sum of one plus the cardinality
of members omitting it.

| Singleton cores | Other cores and peripheral points | Terminal certificates |
|---:|:---|---:|
| 7 | A tied pair, and a tied pair with one peripheral point | 22 |
| 8 | A tied triple with one peripheral point | 5 |

A peripheral point can be omitted only when its whole core is omitted.
It need not be omitted whenever that core is omitted. That is why these
profiles are distinct from larger tied cores with no peripheral points.

When the family contains a singleton or pair, the proofs apply general
lemmas. Otherwise they use a finite case split by symmetry and exact
integer certificates. The compiled proof is checked with standard Lean
axioms only and does not trust the numerical search. These are not proofs
of the full twelve-point case or the unrestricted conjecture.

Replay from a built Mathlib checkout for Lean 4.33.1:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
lake env python3 "$dir/check-cardinality.py" CardinalityTwelveSevenTwoPairsPeripheralCompleteProfile
lake env python3 "$dir/check-cardinality.py" CardinalityTwelveEightTiedTriplePeripheralCompleteProfile
```
