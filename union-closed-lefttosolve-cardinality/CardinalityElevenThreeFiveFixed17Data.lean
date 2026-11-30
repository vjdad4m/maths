import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey17 : TriFiveProfile := ⟨0,2,2,1⟩
def triFixedMasks17 : List ℕ := [307, 460, 496]
def triFixedLow17 : List ℕ := [19, 35, 49, 50, 51, 76, 112, 140, 176, 196, 200, 204, 208, 224, 240, 259, 268, 273, 274, 275, 289, 290, 291, 304, 305, 306, 324, 328, 332, 336, 352, 368, 388, 392, 396, 400, 416, 432, 448, 452, 456, 464, 480]
theorem triFixedLowCover17 : ∀ x∈List.range 2048, triInside triFixedMasks17 x → x∈triFixedLow17 := by decide +kernel
theorem triFixedMaskOK17 : triFixedKey17.masks=triFixedMasks17 := by decide
end UnionClosedBoundary.FiniteMask
