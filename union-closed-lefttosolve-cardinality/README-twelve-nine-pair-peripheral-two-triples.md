# A two-triple branch of the twelve-point tied-pair profile

For [MO-490051](https://mathoverflow.net/questions/490051), this
certificate covers the omission profile with nine singleton cores
and a tied pair with one peripheral point, **assuming two specific
encoded member triples are present**. They have masks 7 and 25,
corresponding to `{0,1,2}` and `{0,3,4}` in the singleton part of
the encoding. The two triples meet in one point. This does not yet
cover the entire omission profile.

The certificate has four terminal integer combinations. The final
Lean theorem includes the separate treatment of singleton or pair
members, and uses only the standard kernel axioms. The largest
certificate leaves may need more than the default 3.5 GB Lean limit.
From a matching Mathlib checkout for Lean 4.33.1:

```sh
dir=/absolute/path/to/maths/union-closed-lefttosolve-cardinality
lake env python3 "$dir/check-cardinality.py" \
  CardinalityTwelveNinePairPeripheralTwoTripleBranchSound --lean-memory-mb 5150
```
