import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizePairFour3_235 :
    ∀ c ∈ sextics, 235 < c → ∀ d ∈ sextics, c < d → cert4 119 235 c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
