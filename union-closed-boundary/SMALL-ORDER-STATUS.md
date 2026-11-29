# Finite certificate component for the equal-weight fifth-degree problem

All 36 explicit Boolean-and-integer residual profiles of orders five
through seven are infeasible. This is a checked result for those finite
models, not yet a statement about all union-closed families.

* SmallOrderChecker: a refutation tree uses binary splits, Horn
  contradictions, and lower bounds on integer rows required to be negative.
* SmallOrderSpec: computes masks, rows, Horn constraints, and initial marks.
* SmallOrderProfiles: enumerates all count vectors with at least one asymmetric
  pair and total size at most seven.
* SmallOrderCompact5, SmallOrderEasy6, SmallOrderHard6, SmallOrderCompact7:
  certificates checked with reflexivity. SmallOrderAudit prints the
  dependencies of the order-five and order-seven theorems; the order-six
  modules print their own.
* SmallOrderRowSum: sums strict integer constraints before computing
  lower bounds. This reduces the two difficult order-six certificates
  to 10 and 19 forced assignments, respectively.
* SmallOrderComplete: verifies that all profiles are covered and combines
  their certificates into `residual_profile_unsat`.

Still needed: semantic transport from least-core families to the finite
models and proof that the normalization covers actual families. The
proved equal-weight result on arbitrary families is still
`phan_fifth_uniform_eight`.

After the main package has been built, replay the modules above in
dependency order using its Lean 4.19.0 and Mathlib configuration.
