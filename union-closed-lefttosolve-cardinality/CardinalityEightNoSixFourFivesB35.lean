import CardinalityEightNoSixFourFivesBranches
namespace UnionClosedBoundary.EightNoSixFourFives
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem branchB35 : ∀ a ∈ candidates, 35 ≤ a → a < 56 → branch a = false := by
  decide +kernel
#print axioms branchB35
end UnionClosedBoundary.EightNoSixFourFives
