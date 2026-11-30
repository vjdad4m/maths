import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey33 : TriFiveProfile := ⟨1,1,1,3⟩
def triFixedMasks33 : List ℕ := [59, 61, 62]
def triFixedLow33 : List ℕ := [11, 13, 14, 19, 21, 22, 25, 26, 27, 28, 29, 30, 35, 37, 38, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 56, 57, 58, 60]
theorem triFixedLowCover33 : ∀ x∈List.range 2048, triInside triFixedMasks33 x → x∈triFixedLow33 := by decide +kernel
theorem triFixedMaskOK33 : triFixedKey33.masks=triFixedMasks33 := by decide
end UnionClosedBoundary.FiniteMask
