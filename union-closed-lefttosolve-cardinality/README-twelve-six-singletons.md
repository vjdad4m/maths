# Two more twelve-point profiles with six singleton cores

These two cases of [MathOverflow 490051](https://mathoverflow.net/questions/490051)
give a point where the total cardinality over sets containing it is at
least the sum of one plus the cardinality over sets omitting it.

Both profiles have six singleton cores and no peripheral points. Their
remaining cores are respectively a tied pair plus a tied four, and
one tied six. General lemmas cover families with a singleton or pair.
Otherwise the first profile uses two exact terminal certificates and the
second one. The final Lean theorems use only the standard axioms.

From an already built matching Mathlib checkout for Lean 4.33.1:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
lake env python3 "$dir/check-cardinality.py" CardinalityTwelveSixTiedPairFourCompleteProfile
lake env python3 "$dir/check-cardinality.py" CardinalityTwelveSixTiedSixCompleteProfile
```
