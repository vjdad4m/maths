import CardinalityEightSexticOrbitQuarticsData

namespace UnionClosedBoundary.SexticOrbits
set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
theorem qCheck8_18 : ∀ j ∈ List.range 190, 180 ≤ j → quarticAudit 8 j := by decide +kernel
end UnionClosedBoundary.SexticOrbits
