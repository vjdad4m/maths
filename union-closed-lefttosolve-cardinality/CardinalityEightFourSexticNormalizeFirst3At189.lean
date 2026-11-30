import CardinalityEightFourSexticNormalizeCore

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem normalizePairFour3_189 :
    ∀ c ∈ sextics, 189 < c → ∀ d ∈ sextics, c < d → cert4 119 189 c d := by
  decide +kernel
end UnionClosedBoundary.FourSexticNormalize
