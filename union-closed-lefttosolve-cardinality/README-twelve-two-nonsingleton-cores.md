# Two more twelve-point cases with two nonsingleton omission cores

These two cases of [MathOverflow 490051](https://mathoverflow.net/questions/490051)
give a point at which the sum of the cardinalities of family members
containing it is at least the sum of one plus the cardinalities of the
members omitting it. In both cases the family is union-closed, the universe
has twelve points, and the omission shape has no peripheral points.

| Singleton cores | Remaining tied cores | Exact terminal certificates |
|---:|:---|---:|
| 7 | One pair and one triple | 16 |
| 6 | Two triples | 2 |

A singleton core has its complementary eleven-set in the family. The
points in a nonsingleton core occur together or are all omitted. These are
specific profiles, not a result for all twelve-point families.

For members of size one or two the exported theorems use general
structural lemmas. Otherwise the proof tree uses permutations preserving
the shape to distinguish the presence and absence of selected set patterns.
Each terminal certificate gives an exact contradiction to union closure and
negative scores for every point. Lean checks the reasoning and the integer
multipliers independently of the program that found them.

Replay from a built Mathlib checkout for Lean 4.33.1:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
lake env python3 "$dir/check-cardinality.py" CardinalityTwelveSevenTiedPairTripleCompleteProfile
lake env python3 "$dir/check-cardinality.py" CardinalityTwelveSixTwoTiedTriplesCompleteProfile
```

The exported theorems audit `propext`, `Classical.choice`, and `Quot.sound`.
