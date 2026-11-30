import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey13 : TriFiveProfile := ⟨0,0,3,1⟩
def triFixedMasks13 : List ℕ := [527, 976, 992]
def triFixedLow13 : List ℕ := [7, 11, 13, 14, 15, 208, 224, 336, 352, 400, 416, 448, 464, 480, 515, 517, 518, 519, 521, 522, 523, 524, 525, 526, 592, 608, 656, 672, 704, 720, 736, 784, 800, 832, 848, 864, 896, 912, 928, 960]
theorem triFixedLowCover13 : ∀ x∈List.range 2048, triInside triFixedMasks13 x → x∈triFixedLow13 := by decide +kernel
theorem triFixedMaskOK13 : triFixedKey13.masks=triFixedMasks13 := by decide
end UnionClosedBoundary.FiniteMask
