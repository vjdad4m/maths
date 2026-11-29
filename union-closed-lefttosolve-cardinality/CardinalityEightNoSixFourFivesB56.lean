import CardinalityEightNoSixFourFivesBranches
namespace UnionClosedBoundary.EightNoSixFourFives
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem branchB56 : ∀ a ∈ candidates, 56 ≤ a → a < 90 → branch a = false := by
  decide +kernel
#print axioms branchB56
end UnionClosedBoundary.EightNoSixFourFives
