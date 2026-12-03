# The twelve-point profile with eight singleton cores and two attached points

This is one [MO-490051](https://mathoverflow.net/questions/490051)
cardinality-weighted case. The omission profile has eight plain
singleton cores and a tied pair with two attached peripheral points.
The final Lean theorem also handles any family member of size one
or two, and checks an exact 26-leaf integer certificate for the
remaining families. The whole twelve-point inequality is not claimed.

From a matching Mathlib checkout for Lean 4.33.1:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
lake env python3 "$dir/check-twelve-peripheral.py" eight-pair
```

The driver verifies a SHA-256 manifest, reconstructs the archived
Lean sources and replays them without searching. The final theorem
uses only the standard kernel axioms.
