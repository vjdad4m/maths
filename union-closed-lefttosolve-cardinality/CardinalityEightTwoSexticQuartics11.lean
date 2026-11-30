import CardinalityEightTwoSexticQuarticsCore

namespace UnionClosedBoundary.TwoSexticQuartics
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem verified243 : ∀ e ∈ sextics, 243 < e → qcap 243 e := by decide +kernel
theorem verified245 : ∀ e ∈ sextics, 245 < e → qcap 245 e := by decide +kernel
end UnionClosedBoundary.TwoSexticQuartics
