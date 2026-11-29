import CardinalityEightNoSixFourFivesBranches
namespace UnionClosedBoundary.EightNoSixFourFives
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem branchB13 : ∀ a ∈ candidates, 12 ≤ a → a < 14 → branch a = false := by
  decide +kernel
#print axioms branchB13
end UnionClosedBoundary.EightNoSixFourFives
