import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey25 : TriFiveProfile := ⟨0,0,2,2⟩
def triFixedMasks25 : List ℕ := [391, 488, 496]
def triFixedLow25 : List ℕ := [7, 104, 112, 131, 133, 134, 135, 168, 176, 200, 208, 224, 232, 240, 259, 261, 262, 263, 296, 304, 328, 336, 352, 360, 368, 385, 386, 387, 388, 389, 390, 392, 400, 416, 424, 432, 448, 456, 464, 480]
theorem triFixedLowCover25 : ∀ x∈List.range 2048, triInside triFixedMasks25 x → x∈triFixedLow25 := by decide +kernel
theorem triFixedMaskOK25 : triFixedKey25.masks=triFixedMasks25 := by decide
end UnionClosedBoundary.FiniteMask
