import CardinalityEightNoSixFourFivesBranches
namespace UnionClosedBoundary.EightNoSixFourFives
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem branchB90 : ∀ a ∈ candidates, 90 ≤ a → a < 256 → branch a = false := by
  decide +kernel
#print axioms branchB90
end UnionClosedBoundary.EightNoSixFourFives
