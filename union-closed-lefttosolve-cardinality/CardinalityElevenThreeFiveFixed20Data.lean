import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey20 : TriFiveProfile := ⟨1,1,3,1⟩
def triFixedMasks20 : List ℕ := [143, 244, 248]
def triFixedLow20 : List ℕ := [7, 11, 13, 14, 15, 52, 56, 84, 88, 100, 104, 112, 116, 120, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 148, 152, 164, 168, 176, 180, 184, 196, 200, 208, 212, 216, 224, 228, 232, 240]
theorem triFixedLowCover20 : ∀ x∈List.range 2048, triInside triFixedMasks20 x → x∈triFixedLow20 := by decide +kernel
theorem triFixedMaskOK20 : triFixedKey20.masks=triFixedMasks20 := by decide
end UnionClosedBoundary.FiniteMask
