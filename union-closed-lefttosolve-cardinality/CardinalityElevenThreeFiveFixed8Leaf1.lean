import CardinalityElevenThreeFiveFixed8Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars8_1 : List ℕ := [35, 44, 67, 97, 98, 99, 131, 161, 162, 163, 193, 194, 195, 208, 224, 225, 226, 227, 239, 268, 292, 296, 300, 336, 400, 448, 464, 487, 491, 495, 499, 524, 548, 552, 556, 592, 656, 704, 720, 743, 747, 751, 755, 772, 776, 780, 784, 800, 804, 808, 812, 832, 848, 877, 878, 879, 892, 896, 912, 941, 942, 943, 956, 960, 976, 979, 988, 995, 998, 999, 1003, 1004, 1005, 1006, 1007, 1009, 1010, 1011, 1016, 1020]
private def triFixedRows8_1 : List TriRow := [
  ⟨44,227,true,9⟩,
  ⟨67,704,false,18⟩,
  ⟨97,592,false,11⟩,
  ⟨97,812,true,9⟩,
  ⟨98,832,false,11⟩,
  ⟨98,812,true,9⟩,
  ⟨99,812,true,19⟩,
  ⟨131,400,false,14⟩,
  ⟨161,812,true,9⟩,
  ⟨161,976,true,9⟩,
  ⟨162,812,true,9⟩,
  ⟨162,976,true,9⟩,
  ⟨163,812,true,19⟩,
  ⟨193,896,false,17⟩,
  ⟨194,812,true,22⟩,
  ⟨195,208,false,10⟩,
  ⟨195,976,true,9⟩,
  ⟨208,226,false,9⟩,
  ⟨224,592,false,10⟩,
  ⟨225,812,true,19⟩,
  ⟨226,772,true,9⟩,
  ⟨268,336,false,16⟩,
  ⟨292,227,true,9⟩,
  ⟨296,227,true,9⟩,
  ⟨300,227,true,18⟩,
  ⟨464,227,true,9⟩,
  ⟨524,976,true,9⟩,
  ⟨548,227,true,9⟩,
  ⟨552,227,true,9⟩,
  ⟨552,976,true,9⟩,
  ⟨556,227,true,19⟩,
  ⟨656,776,false,9⟩,
  ⟨720,227,true,9⟩,
  ⟨780,784,false,18⟩,
  ⟨800,848,false,9⟩,
  ⟨804,227,true,19⟩,
  ⟨808,227,true,18⟩,
  ⟨832,227,true,9⟩,
  ⟨848,812,true,9⟩,
  ⟨912,812,true,9⟩,
  ⟨960,812,true,9⟩,
  ⟨227,812,true,61⟩,
  ⟨227,976,true,23⟩,
  ⟨812,976,true,23⟩
]
def triFixedProof8_1 : TriFixedProof triFixedMasks8 [] :=
  .leaf triFixedVars8_1 triFixedRows8_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow8, a∈triFixedVars8_1) _ (triFixedLowCover8 _ h hx))
#print axioms triFixedProof8_1
end UnionClosedBoundary.FiniteMask
