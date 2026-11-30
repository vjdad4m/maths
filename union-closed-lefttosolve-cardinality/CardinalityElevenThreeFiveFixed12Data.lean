import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey12 : TriFiveProfile := ⟨0,0,2,1⟩
def triFixedMasks12 : List ℕ := [1039, 1840, 1984]
def triFixedLow12 : List ℕ := [7, 11, 13, 14, 15, 304, 448, 560, 704, 784, 800, 816, 832, 896, 960, 1027, 1029, 1030, 1031, 1033, 1034, 1035, 1036, 1037, 1038, 1072, 1216, 1296, 1312, 1328, 1344, 1408, 1472, 1552, 1568, 1584, 1600, 1664, 1728, 1792, 1808, 1824, 1856, 1920]
theorem triFixedLowCover12 : ∀ x∈List.range 2048, triInside triFixedMasks12 x → x∈triFixedLow12 := by decide +kernel
theorem triFixedMaskOK12 : triFixedKey12.masks=triFixedMasks12 := by decide
end UnionClosedBoundary.FiniteMask
