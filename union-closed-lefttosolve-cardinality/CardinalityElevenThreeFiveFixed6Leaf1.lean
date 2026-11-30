import CardinalityElevenThreeFiveFixed6Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars6_1 : List ℕ := [7, 35, 37, 38, 39, 67, 69, 70, 71, 97, 98, 99, 100, 101, 102, 103, 168, 208, 296, 336, 392, 400, 416, 424, 448, 464, 495, 503, 552, 592, 623, 631, 648, 656, 672, 680, 704, 720, 751, 759, 776, 784, 800, 808, 832, 848, 871, 879, 887, 896, 904, 912, 928, 936, 943, 960, 976, 983, 999, 1003, 1005, 1006, 1007, 1011, 1013, 1014, 1015, 1016]
private def triFixedRows6_1 : List TriRow := [
  ⟨7,936,true,19⟩,
  ⟨35,976,true,14⟩,
  ⟨37,976,true,14⟩,
  ⟨38,976,true,14⟩,
  ⟨67,936,true,14⟩,
  ⟨69,936,true,13⟩,
  ⟨70,936,true,13⟩,
  ⟨71,976,true,19⟩,
  ⟨101,936,true,10⟩,
  ⟨102,936,true,10⟩,
  ⟨168,208,false,13⟩,
  ⟨296,336,false,13⟩,
  ⟨392,103,true,23⟩,
  ⟨400,424,false,13⟩,
  ⟨416,912,false,10⟩,
  ⟨464,103,true,19⟩,
  ⟨552,592,false,14⟩,
  ⟨552,103,true,9⟩,
  ⟨592,103,true,9⟩,
  ⟨648,960,false,17⟩,
  ⟨656,776,false,18⟩,
  ⟨672,832,false,14⟩,
  ⟨680,103,true,19⟩,
  ⟨704,904,false,10⟩,
  ⟨720,103,true,19⟩,
  ⟨784,103,true,23⟩,
  ⟨800,848,false,19⟩,
  ⟨808,103,true,19⟩,
  ⟨832,103,true,9⟩,
  ⟨896,103,true,21⟩,
  ⟨103,936,true,61⟩,
  ⟨103,976,true,61⟩,
  ⟨936,976,true,9⟩
]
def triFixedProof6_1 : TriFixedProof triFixedMasks6 [] :=
  .leaf triFixedVars6_1 triFixedRows6_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow6, a∈triFixedVars6_1) _ (triFixedLowCover6 _ h hx))
#print axioms triFixedProof6_1
end UnionClosedBoundary.FiniteMask
