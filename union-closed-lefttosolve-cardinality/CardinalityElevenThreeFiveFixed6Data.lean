import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey6 : TriFiveProfile := ⟨1,1,3,0⟩
def triFixedMasks6 : List ℕ := [103, 936, 976]
def triFixedLow6 : List ℕ := [7, 35, 37, 38, 39, 67, 69, 70, 71, 97, 98, 99, 100, 101, 102, 168, 208, 296, 336, 392, 400, 416, 424, 448, 464, 552, 592, 648, 656, 672, 680, 704, 720, 776, 784, 800, 808, 832, 848, 896, 904, 912, 928, 960]
theorem triFixedLowCover6 : ∀ x∈List.range 2048, triInside triFixedMasks6 x → x∈triFixedLow6 := by decide +kernel
theorem triFixedMaskOK6 : triFixedKey6.masks=triFixedMasks6 := by decide
end UnionClosedBoundary.FiniteMask
