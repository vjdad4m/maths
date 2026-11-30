import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizeFour16 :
    ∀ b ∈ sextics, 221 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 221 b c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
