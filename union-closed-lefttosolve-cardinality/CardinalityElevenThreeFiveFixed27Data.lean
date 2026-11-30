import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey27 : TriFiveProfile := ⟨0,1,2,2⟩
def triFixedMasks27 : List ℕ := [203, 244, 248]
def triFixedLow27 : List ℕ := [11, 52, 56, 67, 73, 74, 75, 84, 88, 100, 104, 112, 116, 120, 131, 137, 138, 139, 148, 152, 164, 168, 176, 180, 184, 193, 194, 195, 196, 200, 201, 202, 208, 212, 216, 224, 228, 232, 240]
theorem triFixedLowCover27 : ∀ x∈List.range 2048, triInside triFixedMasks27 x → x∈triFixedLow27 := by decide +kernel
theorem triFixedMaskOK27 : triFixedKey27.masks=triFixedMasks27 := by decide
end UnionClosedBoundary.FiniteMask
