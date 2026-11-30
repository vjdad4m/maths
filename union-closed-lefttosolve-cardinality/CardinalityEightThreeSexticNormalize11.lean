import CardinalityEightThreeSexticNormalizeCore

namespace UnionClosedBoundary.ThreeSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem normalize11 : ∀ b ∈ sextics, 189 < b → ∀ c ∈ sextics, b < c → cert 189 b c := by
  decide +kernel
end UnionClosedBoundary.ThreeSexticNormalize
