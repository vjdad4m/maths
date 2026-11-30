import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified246 : ∀ e ∈ sextics, 246 < e → qcap 246 e := by decide +kernel
theorem verified249 : ∀ e ∈ sextics, 249 < e → qcap 249 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
