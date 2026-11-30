import CardinalityElevenThreeFiveFixed18Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars18_1 : List ℕ := [67, 76, 131, 176, 193, 194, 195, 268, 304, 324, 328, 332, 400, 416, 432, 463, 499, 508, 515, 524, 560, 577, 578, 579, 580, 584, 588, 641, 642, 643, 656, 672, 688, 704, 705, 706, 707, 719, 755, 764, 772, 776, 780, 784, 800, 816, 832, 836, 840, 844, 847, 892, 896, 911, 912, 928, 944, 947, 956, 967, 971, 973, 974, 975, 979, 988, 995, 1004, 1009, 1010, 1011, 1012, 1016, 1020]
private def triFixedRows18_1 : List TriRow := [
  ⟨67,584,false,22⟩,
  ⟨76,193,false,10⟩,
  ⟨76,432,true,2⟩,
  ⟨76,688,true,9⟩,
  ⟨131,416,false,4⟩,
  ⟨131,780,true,5⟩,
  ⟨131,944,true,9⟩,
  ⟨176,332,true,3⟩,
  ⟨176,642,false,8⟩,
  ⟨176,707,true,9⟩,
  ⟨193,844,true,4⟩,
  ⟨193,944,true,9⟩,
  ⟨194,328,false,5⟩,
  ⟨194,416,false,16⟩,
  ⟨195,332,true,8⟩,
  ⟨195,432,true,9⟩,
  ⟨268,304,false,7⟩,
  ⟨268,643,true,4⟩,
  ⟨268,896,false,5⟩,
  ⟨304,328,false,15⟩,
  ⟨324,400,false,23⟩,
  ⟨332,432,true,4⟩,
  ⟨515,524,false,18⟩,
  ⟨515,832,false,3⟩,
  ⟨524,578,false,5⟩,
  ⟨560,776,false,22⟩,
  ⟨577,588,false,4⟩,
  ⟨577,772,false,9⟩,
  ⟨577,800,false,8⟩,
  ⟨578,588,false,6⟩,
  ⟨578,944,true,9⟩,
  ⟨579,580,false,10⟩,
  ⟨579,844,true,9⟩,
  ⟨580,642,false,12⟩,
  ⟨588,707,true,9⟩,
  ⟨641,928,false,17⟩,
  ⟨641,844,true,4⟩,
  ⟨643,656,false,5⟩,
  ⟨643,896,false,8⟩,
  ⟨656,705,false,17⟩,
  ⟨672,772,false,13⟩,
  ⟨672,844,true,9⟩,
  ⟨688,704,false,9⟩,
  ⟨704,784,false,13⟩,
  ⟨706,896,false,9⟩,
  ⟨706,844,true,9⟩,
  ⟨780,800,false,5⟩,
  ⟨780,944,true,9⟩,
  ⟨784,707,true,9⟩,
  ⟨800,707,true,9⟩,
  ⟨816,832,false,10⟩,
  ⟨816,844,true,8⟩,
  ⟨832,912,false,9⟩,
  ⟨836,707,true,9⟩,
  ⟨836,944,true,9⟩,
  ⟨840,707,true,9⟩,
  ⟨840,944,true,9⟩,
  ⟨912,844,true,9⟩,
  ⟨707,844,true,23⟩,
  ⟨707,944,true,23⟩,
  ⟨844,944,true,23⟩
]
def triFixedProof18_1 : TriFixedProof triFixedMasks18 [] :=
  .leaf triFixedVars18_1 triFixedRows18_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow18, a∈triFixedVars18_1) _ (triFixedLowCover18 _ h hx))
#print axioms triFixedProof18_1
end UnionClosedBoundary.FiniteMask
