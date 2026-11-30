import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizeFour23 :
    ∀ b ∈ sextics, 245 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 245 b c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
