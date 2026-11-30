import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified111 : ∀ e ∈ sextics, 111 < e → qcap 111 e := by decide +kernel
theorem verified119 : ∀ e ∈ sextics, 119 < e → qcap 119 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
