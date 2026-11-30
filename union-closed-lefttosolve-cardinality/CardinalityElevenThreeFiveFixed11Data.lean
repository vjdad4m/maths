import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey11 : TriFiveProfile := ⟨2,2,3,0⟩
def triFixedMasks11 : List ℕ := [31, 230, 248]
def triFixedLow11 : List ℕ := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 38, 56, 70, 88, 98, 100, 102, 104, 112, 120, 134, 152, 162, 164, 166, 168, 176, 184, 194, 196, 198, 200, 208, 216, 224, 226, 228, 232, 240]
theorem triFixedLowCover11 : ∀ x∈List.range 2048, triInside triFixedMasks11 x → x∈triFixedLow11 := by decide +kernel
theorem triFixedMaskOK11 : triFixedKey11.masks=triFixedMasks11 := by decide
end UnionClosedBoundary.FiniteMask
