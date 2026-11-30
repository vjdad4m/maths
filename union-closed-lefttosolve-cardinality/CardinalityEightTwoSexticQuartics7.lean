import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified215 : ∀ e ∈ sextics, 215 < e → qcap 215 e := by decide +kernel
theorem verified219 : ∀ e ∈ sextics, 219 < e → qcap 219 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
