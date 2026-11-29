# Finite certificate component for the equal-weight fifth-degree problem

All 36 explicit Boolean-and-integer residual profiles of orders five
through seven are infeasible. This is a checked result for those finite
models. The semantic bridge below also applies to actual finite-set
families once their least cores are labeled by a certified profile.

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

The semantic bridge is checked in Lean with standard axioms:

* SmallOrderDirect independently counts the five-element windows in
  each of the 36 profiles and checks every row against that count.
* SmallOrderMaskFamily transfers actual intersection closure and core
  membership to the Horn constraints and forced marks.
* SmallOrderBitsets and SmallOrderWindowTransport relate masks to subsets
  of `Fin n`, preserving intersection, inclusion and cardinality and
  counting each five-element subset exactly once.
* SmallOrderNormalized proves `normalized_balance` for every actual
  intersection-closed family of subsets of `Fin n`, for n = 5, 6 or 7,
  whose least cores admit one of the explicit residual labelings.
  It identifies the numerical score with the conjecture's actual window
  balance rather than postulating this equality.

SmallOrderBlocks proves that the residual least cores do partition into the
required rooted stars and mutual blocks, and SmallOrderResidual discharges
all other core branches. Still needed: order and relabel the blocks into
the exact mask profile and apply the checked theorem. The proved equal-weight result on all
families is still `phan_fifth_uniform_eight` for n ≥ 8.

After building the earlier finite-certificate modules, replay
SmallOrderDirect, SmallOrderMaskFamily, SmallOrderBitsets,
SmallOrderWindowTransport and SmallOrderNormalized in that order with
Lean 4.19.0 and the same Mathlib version.

The structural modules can be replayed after their dependencies: build
SmallOrderBlocks (imports FourthDegree), then SmallOrderResidual (also
imports FifthGroupUniform).
