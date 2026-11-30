import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey0 : TriFiveProfile := ⟨0,0,4,0⟩
def triFixedMasks0 : List ℕ := [31, 1952, 1984]
def triFixedLow0 : List ℕ := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 416, 448, 672, 704, 800, 832, 896, 928, 960, 1184, 1216, 1312, 1344, 1408, 1440, 1472, 1568, 1600, 1664, 1696, 1728, 1792, 1824, 1856, 1920]
theorem triFixedLowCover0 : ∀ x∈List.range 2048, triInside triFixedMasks0 x → x∈triFixedLow0 := by decide +kernel
theorem triFixedMaskOK0 : triFixedKey0.masks=triFixedMasks0 := by decide
end UnionClosedBoundary.FiniteMask
