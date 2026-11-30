import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey10 : TriFiveProfile := ⟨2,2,2,0⟩
def triFixedMasks10 : List ℕ := [121, 410, 484]
def triFixedLow10 : List ℕ := [25, 26, 41, 49, 56, 57, 73, 81, 88, 89, 97, 100, 104, 105, 112, 113, 120, 138, 146, 152, 154, 164, 196, 224, 228, 266, 274, 280, 282, 292, 324, 352, 356, 386, 388, 392, 394, 400, 402, 408, 416, 420, 448, 452, 480]
theorem triFixedLowCover10 : ∀ x∈List.range 2048, triInside triFixedMasks10 x → x∈triFixedLow10 := by decide +kernel
theorem triFixedMaskOK10 : triFixedKey10.masks=triFixedMasks10 := by decide
end UnionClosedBoundary.FiniteMask
