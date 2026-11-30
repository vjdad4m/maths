import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizeFour21 :
    ∀ b ∈ sextics, 238 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 238 b c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
