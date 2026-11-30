import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey22 : TriFiveProfile := ⟨2,2,2,1⟩
def triFixedMasks22 : List ℕ := [79, 115, 124]
def triFixedLow22 : List ℕ := [7, 11, 13, 14, 15, 19, 28, 35, 44, 49, 50, 51, 52, 56, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 88, 92, 97, 98, 99, 100, 104, 108, 112, 113, 114, 116, 120]
theorem triFixedLowCover22 : ∀ x∈List.range 2048, triInside triFixedMasks22 x → x∈triFixedLow22 := by decide +kernel
theorem triFixedMaskOK22 : triFixedKey22.masks=triFixedMasks22 := by decide
end UnionClosedBoundary.FiniteMask
