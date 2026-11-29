# Finite certificate component for the equal-weight fifth-degree problem

The numeric infeasibility checks for the seven order-five and seventeen
order-seven residual profiles replay through Lean's kernel. These are
statements about explicit Boolean-and-integer models, not yet statements
about all union-closed families.

* SmallOrderChecker: a refutation tree uses binary splits, Horn
  contradictions, and lower bounds on integer rows required to be negative.
* SmallOrderSpec: computes masks, rows, Horn constraints, and initial marks.
* SmallOrderProfiles: enumerates all count vectors with at least one asymmetric
  pair and total size at most seven.
* SmallOrderCompact5 and SmallOrderCompact7: certificates checked with
  reflexivity. SmallOrderAudit prints all 24 theorem dependencies.

Still needed: semantic transport from least-core families to the finite
models, proof that the normalization covers actual families, and a
low-memory kernel replay for order six. No order-six certificate is claimed
here. The proved equal-weight result on arbitrary families is still
`phan_fifth_uniform_eight`.
