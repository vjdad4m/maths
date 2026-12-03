# A twelve-point profile with a singleton carrying a peripheral point

This is one case of [MathOverflow 490051](https://mathoverflow.net/questions/490051).
It has seven plain singleton cores, one singleton core with a peripheral
point, and one tied triple:
`[(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(1,1),(3,0)]`.

In a union-closed family with this omission encoding, there is a point
whose total cardinality over sets containing it is at least the sum of
one plus the cardinality over sets omitting it. This is a different case
from attaching the peripheral point to the triple.

The witness relies on general lemmas if there is a singleton or a
two-element set. Otherwise the proof tree uses 20 exact terminal
certificates and verified symmetry maps. The exported theorem is
`cardinalityWeighted_twelve_eight_single_peripheral_triple`, with only
standard Lean axioms.

From an already built matching Mathlib checkout for Lean 4.33.1:

```sh
lake env python3 /path/to/maths/union-closed-lefttosolve-cardinality/check-cardinality.py CardinalityTwelveEightSinglePeripheralTripleCompleteProfile
```
