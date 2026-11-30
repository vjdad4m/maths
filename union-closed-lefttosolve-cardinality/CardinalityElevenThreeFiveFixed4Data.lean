import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey4 : TriFiveProfile := ⟨0,2,3,0⟩
def triFixedMasks4 : List ℕ := [103, 920, 992]
def triFixedLow4 : List ℕ := [7, 35, 37, 38, 39, 67, 69, 70, 71, 97, 98, 99, 100, 101, 102, 152, 224, 280, 352, 392, 400, 408, 416, 448, 480, 536, 608, 648, 656, 664, 672, 704, 736, 776, 784, 792, 800, 832, 864, 896, 904, 912, 928, 960]
theorem triFixedLowCover4 : ∀ x∈List.range 2048, triInside triFixedMasks4 x → x∈triFixedLow4 := by decide +kernel
theorem triFixedMaskOK4 : triFixedKey4.masks=triFixedMasks4 := by decide
end UnionClosedBoundary.FiniteMask
