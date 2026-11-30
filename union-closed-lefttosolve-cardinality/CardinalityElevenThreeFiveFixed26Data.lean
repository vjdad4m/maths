import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey26 : TriFiveProfile := ⟨0,1,1,2⟩
def triFixedMasks26 : List ℕ := [419, 460, 496]
def triFixedLow26 : List ℕ := [35, 76, 112, 131, 140, 161, 162, 163, 176, 196, 200, 204, 208, 224, 240, 259, 268, 289, 290, 291, 304, 324, 328, 332, 336, 352, 368, 385, 386, 387, 388, 392, 396, 400, 416, 417, 418, 432, 448, 452, 456, 464, 480]
theorem triFixedLowCover26 : ∀ x∈List.range 2048, triInside triFixedMasks26 x → x∈triFixedLow26 := by decide +kernel
theorem triFixedMaskOK26 : triFixedKey26.masks=triFixedMasks26 := by decide
end UnionClosedBoundary.FiniteMask
