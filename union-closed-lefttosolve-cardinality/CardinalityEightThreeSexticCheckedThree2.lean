import CardinalityEightThreeSexticCoreShapes

namespace UnionClosedBoundary.ThreeSexticNormalize
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkedThree2 : let S : Finset ℕ := {63,159,207}; ∀ r ∈ covered S 3, threeProfile S r := by
  decide +kernel
end UnionClosedBoundary.ThreeSexticNormalize
