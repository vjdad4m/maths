import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified63 : ∀ e ∈ sextics, 63 < e → qcap 63 e := by decide +kernel
theorem verified95 : ∀ e ∈ sextics, 95 < e → qcap 95 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
