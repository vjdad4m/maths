import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey32 : TriFiveProfile := ⟨0,1,1,3⟩
def triFixedMasks32 : List ℕ := [117, 122, 124]
def triFixedLow32 : List ℕ := [21, 26, 28, 37, 42, 44, 49, 50, 52, 53, 56, 58, 60, 69, 74, 76, 81, 82, 84, 85, 88, 90, 92, 97, 98, 100, 101, 104, 106, 108, 112, 113, 114, 116, 120]
theorem triFixedLowCover32 : ∀ x∈List.range 2048, triInside triFixedMasks32 x → x∈triFixedLow32 := by decide +kernel
theorem triFixedMaskOK32 : triFixedKey32.masks=triFixedMasks32 := by decide
end UnionClosedBoundary.FiniteMask
