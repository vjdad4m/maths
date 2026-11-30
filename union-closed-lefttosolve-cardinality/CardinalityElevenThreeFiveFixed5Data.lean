import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey5 : TriFiveProfile := ⟨1,1,2,0⟩
def triFixedMasks5 : List ℕ := [391, 1688, 1888]
def triFixedLow5 : List ℕ := [7, 131, 133, 134, 135, 152, 259, 261, 262, 263, 352, 385, 386, 387, 388, 389, 390, 536, 608, 648, 656, 664, 800, 832, 864, 1048, 1120, 1160, 1168, 1176, 1312, 1344, 1376, 1544, 1552, 1560, 1568, 1600, 1632, 1664, 1672, 1680, 1792, 1824, 1856]
theorem triFixedLowCover5 : ∀ x∈List.range 2048, triInside triFixedMasks5 x → x∈triFixedLow5 := by decide +kernel
theorem triFixedMaskOK5 : triFixedKey5.masks=triFixedMasks5 := by decide
end UnionClosedBoundary.FiniteMask
