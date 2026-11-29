import CardinalityEightSparseTriplesBranches
namespace UnionClosedBoundary.EightSparseTriples
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem branch11 : branch 11 = false := by decide +kernel
#print axioms branch11
end UnionClosedBoundary.EightSparseTriples
