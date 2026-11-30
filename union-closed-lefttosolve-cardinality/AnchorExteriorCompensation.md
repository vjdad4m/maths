# Joint anchor and exterior compensation for three untied gates

Let \(T\) be a member of a finite union-closed family. Let
\(G\subseteq T\) have exactly three points and let \(U\) be disjoint
from \(T\), covering the exterior. Suppose every member meets \(T\)
only within \(G\) or contains all of \(T\).

If \(|T|\ge37\) and \(|U|\le5|T|\), there is a weighted witness
in \(G\cup U\), with no restriction on which trace fibers are
exceptional. This covers arbitrary ground-set orders. The witness
need not lie in \(T\): see the explicit obstruction in
[AnchorSecondMoment.md](AnchorSecondMoment.md).

The certificate weights each gate by \(3|U|\) and each exterior
point by 1. For a fixed exterior of size \(r\), all exterior
points either occur in every member of the fiber or in none.
A trace of size \(a\) therefore contributes exterior aggregate
\[
(2r-|U|)(r+a)-(|U|-r).
\]
Add \(3|U|\) times the gate aggregate. In the resulting budget,
the empty trace can hurt, but pairs and proper triples cannot.
Closure forces one pair when two singleton traces occur, and
three pairs and the proper three-point trace when all three
singletons occur. The minimal budget for each of the four possible
singleton counts is nonnegative by quadratic identities and the
bound on \(|U|\). The argument does not enumerate ground sets or
families.

- `CardinalityThreeGateJointArithmetic.lean`: algebraic certificate.
- `CardinalityThreeGateJointTrace.lean`: local trace budgets.
- `CardinalityThreeGateJointExterior.lean`: global witness theorem.

The exterior ratio and anchor-size hypotheses remain. This is not
the unrestricted three-gate theorem or the full conjecture.
