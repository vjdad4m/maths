import CardinalityEightNoSixFourFivesBranches
namespace UnionClosedBoundary.EightNoSixFourFives
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem branchB14 : ∀ a ∈ candidates, 14 ≤ a → a < 19 → branch a = false := by
  decide +kernel
#print axioms branchB14
end UnionClosedBoundary.EightNoSixFourFives
