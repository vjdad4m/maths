import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey23 : TriFiveProfile := ⟨0,0,0,2⟩
def triFixedMasks23 : List ℕ := [1543, 1592, 1984]
def triFixedLow23 : List ℕ := [7, 56, 448, 515, 517, 518, 519, 536, 552, 560, 568, 704, 832, 896, 960, 1027, 1029, 1030, 1031, 1048, 1064, 1072, 1080, 1216, 1344, 1408, 1472, 1537, 1538, 1539, 1540, 1541, 1542, 1544, 1552, 1560, 1568, 1576, 1584, 1600, 1664, 1728, 1792, 1856, 1920]
theorem triFixedLowCover23 : ∀ x∈List.range 2048, triInside triFixedMasks23 x → x∈triFixedLow23 := by decide +kernel
theorem triFixedMaskOK23 : triFixedKey23.masks=triFixedMasks23 := by decide
end UnionClosedBoundary.FiniteMask
