import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey28 : TriFiveProfile := ⟨1,1,1,2⟩
def triFixedMasks28 : List ℕ := [217, 234, 244]
def triFixedLow28 : List ℕ := [25, 42, 52, 73, 74, 81, 84, 88, 89, 98, 100, 104, 106, 112, 116, 137, 138, 145, 148, 152, 153, 162, 164, 168, 170, 176, 180, 193, 194, 196, 200, 201, 202, 208, 209, 212, 216, 224, 226, 228, 232, 240]
theorem triFixedLowCover28 : ∀ x∈List.range 2048, triInside triFixedMasks28 x → x∈triFixedLow28 := by decide +kernel
theorem triFixedMaskOK28 : triFixedKey28.masks=triFixedMasks28 := by decide
end UnionClosedBoundary.FiniteMask
