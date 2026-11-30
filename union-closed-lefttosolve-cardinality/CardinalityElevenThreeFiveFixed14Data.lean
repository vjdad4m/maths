import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey14 : TriFiveProfile := ⟨0,1,1,1⟩
def triFixedMasks14 : List ℕ := [1287, 1592, 1984]
def triFixedLow14 : List ℕ := [7, 56, 259, 261, 262, 263, 448, 536, 552, 560, 568, 704, 832, 896, 960, 1027, 1029, 1030, 1031, 1048, 1064, 1072, 1080, 1216, 1281, 1282, 1283, 1284, 1285, 1286, 1344, 1408, 1472, 1544, 1552, 1560, 1568, 1576, 1584, 1600, 1664, 1728, 1792, 1856, 1920]
theorem triFixedLowCover14 : ∀ x∈List.range 2048, triInside triFixedMasks14 x → x∈triFixedLow14 := by decide +kernel
theorem triFixedMaskOK14 : triFixedKey14.masks=triFixedMasks14 := by decide
end UnionClosedBoundary.FiniteMask
