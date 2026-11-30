import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey1 : TriFiveProfile := ⟨0,1,3,0⟩
def triFixedMasks1 : List ℕ := [143, 1840, 1984]
def triFixedLow1 : List ℕ := [7, 11, 13, 14, 15, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 304, 448, 560, 704, 784, 800, 816, 832, 896, 960, 1072, 1216, 1296, 1312, 1328, 1344, 1408, 1472, 1552, 1568, 1584, 1600, 1664, 1728, 1792, 1808, 1824, 1856, 1920]
theorem triFixedLowCover1 : ∀ x∈List.range 2048, triInside triFixedMasks1 x → x∈triFixedLow1 := by decide +kernel
theorem triFixedMaskOK1 : triFixedKey1.masks=triFixedMasks1 := by decide
end UnionClosedBoundary.FiniteMask
