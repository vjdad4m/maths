import CardinalityEightThreeSexticNormalizeCore

namespace UnionClosedBoundary.ThreeSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem normalize20 : ∀ b ∈ sextics, 237 < b → ∀ c ∈ sextics, b < c → cert 237 b c := by
  decide +kernel
end UnionClosedBoundary.ThreeSexticNormalize
