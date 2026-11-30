import CardinalityEightThreeSexticCoreShapes

namespace UnionClosedBoundary.ThreeSexticNormalize
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem checkedOuter4 : let S : Finset ℕ := {63,207,243}; outerProfile S := by
  decide +kernel
end UnionClosedBoundary.ThreeSexticNormalize
