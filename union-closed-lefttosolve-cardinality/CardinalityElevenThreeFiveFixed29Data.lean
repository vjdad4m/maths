import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey29 : TriFiveProfile := ⟨1,1,2,2⟩
def triFixedMasks29 : List ℕ := [103, 122, 124]
def triFixedLow29 : List ℕ := [7, 26, 28, 35, 37, 38, 39, 42, 44, 50, 52, 56, 58, 60, 67, 69, 70, 71, 74, 76, 82, 84, 88, 90, 92, 97, 98, 99, 100, 101, 102, 104, 106, 108, 112, 114, 116, 120]
theorem triFixedLowCover29 : ∀ x∈List.range 2048, triInside triFixedMasks29 x → x∈triFixedLow29 := by decide +kernel
theorem triFixedMaskOK29 : triFixedKey29.masks=triFixedMasks29 := by decide
end UnionClosedBoundary.FiniteMask
