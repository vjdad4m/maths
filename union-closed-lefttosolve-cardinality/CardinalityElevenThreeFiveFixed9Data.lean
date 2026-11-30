import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey9 : TriFiveProfile := ⟨1,2,3,0⟩
def triFixedMasks9 : List ℕ := [59, 460, 496]
def triFixedLow9 : List ℕ := [11, 19, 25, 26, 27, 35, 41, 42, 43, 49, 50, 51, 56, 57, 58, 76, 112, 140, 176, 196, 200, 204, 208, 224, 240, 268, 304, 324, 328, 332, 336, 352, 368, 388, 392, 396, 400, 416, 432, 448, 452, 456, 464, 480]
theorem triFixedLowCover9 : ∀ x∈List.range 2048, triInside triFixedMasks9 x → x∈triFixedLow9 := by decide +kernel
theorem triFixedMaskOK9 : triFixedKey9.masks=triFixedMasks9 := by decide
end UnionClosedBoundary.FiniteMask
