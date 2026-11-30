import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey34 : TriFiveProfile := ⟨0,0,0,4⟩
def triFixedMasks34 : List ℕ := [121, 122, 124]
def triFixedLow34 : List ℕ := [25, 26, 28, 41, 42, 44, 49, 50, 52, 56, 57, 58, 60, 73, 74, 76, 81, 82, 84, 88, 89, 90, 92, 97, 98, 100, 104, 105, 106, 108, 112, 113, 114, 116, 120]
theorem triFixedLowCover34 : ∀ x∈List.range 2048, triInside triFixedMasks34 x → x∈triFixedLow34 := by decide +kernel
theorem triFixedMaskOK34 : triFixedKey34.masks=triFixedMasks34 := by decide
end UnionClosedBoundary.FiniteMask
