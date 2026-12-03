# Two more twelve-point cases with seven eleven-element members

For each of these omission profiles, Lean verifies the
[cardinality-weighted inequality in MO-490051](https://mathoverflow.net/questions/490051):
some point belongs to sets whose total cardinality is at least the sum
of one plus the cardinality over sets omitting it.

The profile is specified by pairs (core size, attached peripheral size).
In the first case there are seven plain singleton cores and one tied
triple with two attached peripheral points. In the second case there
are six plain singleton cores, one singleton with an attached
peripheral point, and one tied triple with an attached peripheral point.
Both wrappers handle families with a singleton or pair separately, then
replay an exact integer certificate for the remaining families.

From an already built matching Mathlib checkout for Lean 4.33.1:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
lake env python3 "$dir/check-cardinality.py" CardinalityTwelveSevenTiedTripleTwoPeripheralCompleteProfile
lake env python3 "$dir/check-cardinality.py" CardinalityTwelveSevenSingletonAndTriplePeripheralCompleteProfile
```

These are two profile theorems, not a proof of the unrestricted
twelve-point case.
