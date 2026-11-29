import CardinalityEightNoSixFourFivesBranches
namespace UnionClosedBoundary.EightNoSixFourFives
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem branchB22 : ∀ a ∈ candidates, 22 ≤ a → a < 35 → branch a = false := by
  decide +kernel
#print axioms branchB22
end UnionClosedBoundary.EightNoSixFourFives
