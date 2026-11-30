import CardinalityEightSexticOrbitQuarticsData

namespace UnionClosedBoundary.SexticOrbits
set_option maxHeartbeats 0 in
set_option maxRecDepth 35000 in
theorem qCheck5_2 : ∀ j ∈ List.range 24, 20 ≤ j → quarticAudit 5 j := by decide +kernel
end UnionClosedBoundary.SexticOrbits
