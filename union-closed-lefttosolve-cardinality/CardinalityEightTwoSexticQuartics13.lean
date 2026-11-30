import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified250 : ∀ e ∈ sextics, 250 < e → qcap 250 e := by decide +kernel
theorem verified252 : ∀ e ∈ sextics, 252 < e → qcap 252 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
