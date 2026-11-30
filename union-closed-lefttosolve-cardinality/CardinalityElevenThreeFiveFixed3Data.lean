import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey3 : TriFiveProfile := ⟨0,2,2,0⟩
def triFixedMasks3 : List ℕ := [391, 1592, 1984]
def triFixedLow3 : List ℕ := [7, 56, 131, 133, 134, 135, 259, 261, 262, 263, 385, 386, 387, 388, 389, 390, 448, 536, 552, 560, 568, 704, 832, 896, 960, 1048, 1064, 1072, 1080, 1216, 1344, 1408, 1472, 1544, 1552, 1560, 1568, 1576, 1584, 1600, 1664, 1728, 1792, 1856, 1920]
theorem triFixedLowCover3 : ∀ x∈List.range 2048, triInside triFixedMasks3 x → x∈triFixedLow3 := by decide +kernel
theorem triFixedMaskOK3 : triFixedKey3.masks=triFixedMasks3 := by decide
end UnionClosedBoundary.FiniteMask
