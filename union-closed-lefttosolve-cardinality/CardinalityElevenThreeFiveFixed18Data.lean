import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey18 : TriFiveProfile := ⟨1,1,1,1⟩
def triFixedMasks18 : List ℕ := [707, 844, 944]
def triFixedLow18 : List ℕ := [67, 76, 131, 176, 193, 194, 195, 268, 304, 324, 328, 332, 400, 416, 432, 515, 524, 560, 577, 578, 579, 580, 584, 588, 641, 642, 643, 656, 672, 688, 704, 705, 706, 772, 776, 780, 784, 800, 816, 832, 836, 840, 896, 912, 928]
theorem triFixedLowCover18 : ∀ x∈List.range 2048, triInside triFixedMasks18 x → x∈triFixedLow18 := by decide +kernel
theorem triFixedMaskOK18 : triFixedKey18.masks=triFixedMasks18 := by decide
end UnionClosedBoundary.FiniteMask
