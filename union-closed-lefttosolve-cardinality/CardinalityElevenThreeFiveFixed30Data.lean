import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey30 : TriFiveProfile := ⟨0,0,0,3⟩
def triFixedMasks30 : List ℕ := [451, 460, 496]
def triFixedLow30 : List ℕ := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 336, 352, 368, 385, 386, 387, 388, 392, 396, 400, 416, 432, 448, 449, 450, 452, 456, 464, 480]
theorem triFixedLowCover30 : ∀ x∈List.range 2048, triInside triFixedMasks30 x → x∈triFixedLow30 := by decide +kernel
theorem triFixedMaskOK30 : triFixedKey30.masks=triFixedMasks30 := by decide
end UnionClosedBoundary.FiniteMask
