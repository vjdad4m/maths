import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey16 : TriFiveProfile := ⟨0,1,3,1⟩
def triFixedMasks16 : List ℕ := [279, 488, 496]
def triFixedLow16 : List ℕ := [7, 19, 21, 22, 23, 104, 112, 168, 176, 200, 208, 224, 232, 240, 259, 261, 262, 263, 273, 274, 275, 276, 277, 278, 296, 304, 328, 336, 352, 360, 368, 392, 400, 416, 424, 432, 448, 456, 464, 480]
theorem triFixedLowCover16 : ∀ x∈List.range 2048, triInside triFixedMasks16 x → x∈triFixedLow16 := by decide +kernel
theorem triFixedMaskOK16 : triFixedKey16.masks=triFixedMasks16 := by decide
end UnionClosedBoundary.FiniteMask
