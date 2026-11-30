import CardinalityEightThreeSexticNormalizeCore

namespace UnionClosedBoundary.ThreeSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem normalize25 : ∀ b ∈ sextics, 249 < b → ∀ c ∈ sextics, b < c → cert 249 b c := by
  decide +kernel
end UnionClosedBoundary.ThreeSexticNormalize
