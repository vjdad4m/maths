import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizeFour4 :
    ∀ b ∈ sextics, 123 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 123 b c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
