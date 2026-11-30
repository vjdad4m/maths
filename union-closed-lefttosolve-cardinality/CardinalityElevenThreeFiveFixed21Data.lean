import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey21 : TriFiveProfile := ⟨1,2,2,1⟩
def triFixedMasks21 : List ℕ := [157, 230, 248]
def triFixedLow21 : List ℕ := [13, 21, 25, 28, 29, 38, 56, 70, 88, 98, 100, 102, 104, 112, 120, 133, 134, 137, 140, 141, 145, 148, 149, 152, 153, 156, 162, 164, 166, 168, 176, 184, 194, 196, 198, 200, 208, 216, 224, 226, 228, 232, 240]
theorem triFixedLowCover21 : ∀ x∈List.range 2048, triInside triFixedMasks21 x → x∈triFixedLow21 := by decide +kernel
theorem triFixedMaskOK21 : triFixedKey21.masks=triFixedMasks21 := by decide
end UnionClosedBoundary.FiniteMask
