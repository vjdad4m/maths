import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey7 : TriFiveProfile := ⟨1,1,4,0⟩
def triFixedMasks7 : List ℕ := [31, 488, 496]
def triFixedLow7 : List ℕ := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 104, 112, 168, 176, 200, 208, 224, 232, 240, 296, 304, 328, 336, 352, 360, 368, 392, 400, 416, 424, 432, 448, 456, 464, 480]
theorem triFixedLowCover7 : ∀ x∈List.range 2048, triInside triFixedMasks7 x → x∈triFixedLow7 := by decide +kernel
theorem triFixedMaskOK7 : triFixedKey7.masks=triFixedMasks7 := by decide
end UnionClosedBoundary.FiniteMask
