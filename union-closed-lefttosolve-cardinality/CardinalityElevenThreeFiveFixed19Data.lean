import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey19 : TriFiveProfile := ⟨1,1,2,1⟩
def triFixedMasks19 : List ℕ := [307, 468, 488]
def triFixedLow19 : List ℕ := [19, 35, 49, 50, 51, 84, 104, 148, 168, 196, 200, 208, 212, 224, 232, 259, 273, 274, 275, 276, 289, 290, 291, 296, 304, 305, 306, 324, 328, 336, 340, 352, 360, 388, 392, 400, 404, 416, 424, 448, 452, 456, 464, 480]
theorem triFixedLowCover19 : ∀ x∈List.range 2048, triInside triFixedMasks19 x → x∈triFixedLow19 := by decide +kernel
theorem triFixedMaskOK19 : triFixedKey19.masks=triFixedMasks19 := by decide
end UnionClosedBoundary.FiniteMask
