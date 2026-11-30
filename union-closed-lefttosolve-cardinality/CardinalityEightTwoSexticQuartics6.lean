import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified190 : ∀ e ∈ sextics, 190 < e → qcap 190 e := by decide +kernel
theorem verified207 : ∀ e ∈ sextics, 207 < e → qcap 207 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
