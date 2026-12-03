# The twelve-point omission profile with six singleton cores and three tied pairs

One exact case of the [MO-490051 cardinality-weighted
inequality](https://mathoverflow.net/questions/490051) is now checked.
The omission profile consists of six singleton cores and three tied
pairs, without peripheral points. The full theorem handles member sizes
one and two directly and otherwise uses a 16-leaf integer certificate.
It does not settle the other twelve-point profiles.

From the matching Lean 4.33.1/Mathlib checkout:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
lake env python3 "$dir/check-twelve-peripheral.py" six-pairs
```

The driver verifies the archive SHA-256 and replays its sources. All
185 local theorem dependencies passed the strict replay; the final
theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.
