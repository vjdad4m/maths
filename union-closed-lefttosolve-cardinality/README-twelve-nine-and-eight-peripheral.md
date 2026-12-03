# Two more twelve-point peripheral omission profiles

These results concern the [cardinality-weighted inequality in
MO-490051](https://mathoverflow.net/questions/490051). They settle two
particular profiles, not the general twelve-point statement.

* Nine singleton cores and one tied pair with one peripheral point.
  The exact certificate has 38 terminal combinations. The previous
  two-triple branch is included; the full replay no longer assumes
  that either of those encoded triples is present.
* Six plain singleton cores, two singleton cores each with one
  attached peripheral point, and one tied pair without peripheral
  points. The exact certificate has 35 terminal combinations.

In both theorems families with a singleton or pair are handled
separately. The remaining cases use checked integer combinations of
the union-closure and score inequalities. The final theorem in each
file uses only the standard kernel axioms. From a matching Mathlib
checkout for Lean 4.33.1:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
lake env python3 "$dir/check-twelve-peripheral.py" nine
lake env python3 "$dir/check-twelve-peripheral.py" eight
```

The driver checks the SHA-256 manifest, reconstructs the archived Lean
sources in a temporary directory, and replays them without a search.
Use `--list-only` for the exact import sequence. The nine-singleton
profile defaults to a 5,150 MB Lean limit for its largest leaves.
