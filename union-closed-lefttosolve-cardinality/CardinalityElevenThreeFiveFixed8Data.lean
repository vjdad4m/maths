import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey8 : TriFiveProfile := ⟨1,2,2,0⟩
def triFixedMasks8 : List ℕ := [227, 812, 976]
def triFixedLow8 : List ℕ := [35, 44, 67, 97, 98, 99, 131, 161, 162, 163, 193, 194, 195, 208, 224, 225, 226, 268, 292, 296, 300, 336, 400, 448, 464, 524, 548, 552, 556, 592, 656, 704, 720, 772, 776, 780, 784, 800, 804, 808, 832, 848, 896, 912, 960]
theorem triFixedLowCover8 : ∀ x∈List.range 2048, triInside triFixedMasks8 x → x∈triFixedLow8 := by decide +kernel
theorem triFixedMaskOK8 : triFixedKey8.masks=triFixedMasks8 := by decide
end UnionClosedBoundary.FiniteMask
