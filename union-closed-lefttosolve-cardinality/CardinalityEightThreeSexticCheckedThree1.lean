import CardinalityEightThreeSexticCoreShapes

namespace UnionClosedBoundary.ThreeSexticNormalize
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkedThree1 : let S : Finset ℕ := {63,95,111}; ∀ r ∈ covered S 3, threeProfile S r := by
  decide +kernel
end UnionClosedBoundary.ThreeSexticNormalize
