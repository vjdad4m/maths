import CardinalityEightThreeSexticNormalizeCore

namespace UnionClosedBoundary.ThreeSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem normalize12 : ∀ b ∈ sextics, 190 < b → ∀ c ∈ sextics, b < c → cert 190 b c := by
  decide +kernel
end UnionClosedBoundary.ThreeSexticNormalize
