import CardinalityEightThreeSexticCoreShapes

namespace UnionClosedBoundary.ThreeSexticNormalize
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkedOuter0 : let S : Finset ℕ := {63,95,159}; outerProfile S := by
  decide +kernel
end UnionClosedBoundary.ThreeSexticNormalize
