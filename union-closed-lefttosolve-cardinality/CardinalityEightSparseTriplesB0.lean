import CardinalityEightSparseTriplesBranches
namespace UnionClosedBoundary.EightSparseTriples
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem branchB0 : ∀ a ∈ candidates, 0 ≤ a → a < 11 → branch a = false := by
  decide +kernel
#print axioms branchB0
end UnionClosedBoundary.EightSparseTriples
