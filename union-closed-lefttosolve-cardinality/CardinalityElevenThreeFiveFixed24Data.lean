import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey24 : TriFiveProfile := ⟨0,0,1,2⟩
def triFixedMasks24 : List ℕ := [775, 920, 992]
def triFixedLow24 : List ℕ := [7, 152, 224, 259, 261, 262, 263, 280, 352, 392, 400, 408, 416, 448, 480, 515, 517, 518, 519, 536, 608, 648, 656, 664, 672, 704, 736, 769, 770, 771, 772, 773, 774, 776, 784, 792, 800, 832, 864, 896, 904, 912, 928, 960]
theorem triFixedLowCover24 : ∀ x∈List.range 2048, triInside triFixedMasks24 x → x∈triFixedLow24 := by decide +kernel
theorem triFixedMaskOK24 : triFixedKey24.masks=triFixedMasks24 := by decide
end UnionClosedBoundary.FiniteMask
