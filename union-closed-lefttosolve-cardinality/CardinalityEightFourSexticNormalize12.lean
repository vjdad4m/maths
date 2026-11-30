import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizeFour12 :
    ∀ b ∈ sextics, 190 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 190 b c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
