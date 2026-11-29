import CardinalityEightNoSixFourFivesBranches
namespace UnionClosedBoundary.EightNoSixFourFives
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem branchB19 : ∀ a ∈ candidates, 19 ≤ a → a < 22 → branch a = false := by
  decide +kernel
#print axioms branchB19
end UnionClosedBoundary.EightNoSixFourFives
