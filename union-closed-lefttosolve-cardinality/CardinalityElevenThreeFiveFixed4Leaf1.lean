import CardinalityElevenThreeFiveFixed4Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars4_1 : List ℕ := [7, 35, 37, 38, 39, 67, 69, 70, 71, 97, 98, 99, 100, 101, 102, 103, 152, 224, 255, 280, 352, 383, 392, 400, 408, 416, 448, 480, 495, 503, 511, 536, 608, 639, 648, 656, 664, 672, 704, 736, 751, 759, 767, 776, 784, 792, 800, 832, 864, 879, 887, 895, 896, 904, 912, 920, 927, 928, 955, 957, 958, 960, 987, 989, 990, 992, 999, 1007, 1015, 1017, 1018, 1020, 1021, 1022]
private def triFixedRows4_1 : List TriRow := [
  ⟨7,920,true,23⟩,
  ⟨35,920,true,23⟩,
  ⟨37,920,true,23⟩,
  ⟨38,920,true,23⟩,
  ⟨67,920,true,23⟩,
  ⟨69,920,true,23⟩,
  ⟨70,920,true,23⟩,
  ⟨97,920,true,23⟩,
  ⟨98,920,true,23⟩,
  ⟨100,920,true,23⟩,
  ⟨101,920,true,61⟩,
  ⟨102,920,true,61⟩,
  ⟨152,103,true,23⟩,
  ⟨280,103,true,23⟩,
  ⟨392,103,true,23⟩,
  ⟨400,103,true,23⟩,
  ⟨408,103,true,61⟩,
  ⟨536,103,true,23⟩,
  ⟨648,103,true,23⟩,
  ⟨656,103,true,23⟩,
  ⟨664,103,true,61⟩,
  ⟨776,103,true,23⟩,
  ⟨784,103,true,23⟩,
  ⟨792,103,true,61⟩,
  ⟨904,103,true,61⟩,
  ⟨912,103,true,61⟩,
  ⟨103,992,true,23⟩
]
def triFixedProof4_1 : TriFixedProof triFixedMasks4 [] :=
  .leaf triFixedVars4_1 triFixedRows4_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow4, a∈triFixedVars4_1) _ (triFixedLowCover4 _ h hx))
#print axioms triFixedProof4_1
end UnionClosedBoundary.FiniteMask
