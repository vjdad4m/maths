import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey31 : TriFiveProfile := ⟨0,0,1,3⟩
def triFixedMasks31 : List ℕ := [227, 244, 248]
def triFixedLow31 : List ℕ := [35, 52, 56, 67, 84, 88, 97, 98, 99, 100, 104, 112, 116, 120, 131, 148, 152, 161, 162, 163, 164, 168, 176, 180, 184, 193, 194, 195, 196, 200, 208, 212, 216, 224, 225, 226, 228, 232, 240]
theorem triFixedLowCover31 : ∀ x∈List.range 2048, triInside triFixedMasks31 x → x∈triFixedLow31 := by decide +kernel
theorem triFixedMaskOK31 : triFixedKey31.masks=triFixedMasks31 := by decide
end UnionClosedBoundary.FiniteMask
