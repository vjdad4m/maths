import CardinalityElevenThreeFiveFixedCheck
import CardinalityElevenThreeFivePacking

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
def triFixedKey2 : TriFiveProfile := ⟨0,1,4,0⟩
def triFixedMasks2 : List ℕ := [47, 976, 992]
def triFixedLow2 : List ℕ := [7, 11, 13, 14, 15, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 208, 224, 336, 352, 400, 416, 448, 464, 480, 592, 608, 656, 672, 704, 720, 736, 784, 800, 832, 848, 864, 896, 912, 928, 960]
theorem triFixedLowCover2 : ∀ x∈List.range 2048, triInside triFixedMasks2 x → x∈triFixedLow2 := by decide +kernel
theorem triFixedMaskOK2 : triFixedKey2.masks=triFixedMasks2 := by decide
end UnionClosedBoundary.FiniteMask
