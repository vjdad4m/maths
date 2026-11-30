import CardinalityElevenThreeFiveFixed15Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars15_1 : List ℕ := [7, 67, 69, 70, 71, 152, 224, 280, 352, 392, 400, 408, 416, 448, 480, 487, 515, 517, 518, 519, 536, 577, 578, 579, 580, 581, 582, 583, 607, 608, 648, 656, 664, 672, 704, 719, 727, 735, 736, 743, 776, 784, 792, 800, 832, 847, 855, 863, 864, 871, 896, 904, 912, 920, 923, 925, 926, 927, 928, 935, 960, 975, 983, 986, 987, 988, 989, 990, 991, 992, 995, 997, 998, 999, 1016]
private def triFixedRows15_1 : List TriRow := [
  ⟨7,928,true,9⟩,
  ⟨7,920,true,12⟩,
  ⟨67,920,true,14⟩,
  ⟨67,992,true,9⟩,
  ⟨69,920,true,20⟩,
  ⟨70,920,true,14⟩,
  ⟨70,992,true,9⟩,
  ⟨71,416,true,9⟩,
  ⟨152,583,true,15⟩,
  ⟨224,656,false,14⟩,
  ⟨280,800,false,18⟩,
  ⟨352,580,false,11⟩,
  ⟨392,480,false,19⟩,
  ⟨400,960,false,9⟩,
  ⟨400,583,true,14⟩,
  ⟨408,448,false,19⟩,
  ⟨416,784,false,13⟩,
  ⟨515,920,true,9⟩,
  ⟨517,920,true,9⟩,
  ⟨517,992,true,9⟩,
  ⟨518,704,false,14⟩,
  ⟨518,920,true,9⟩,
  ⟨519,920,true,11⟩,
  ⟨536,583,true,9⟩,
  ⟨577,896,false,20⟩,
  ⟨578,920,true,9⟩,
  ⟨579,920,true,9⟩,
  ⟨580,920,true,9⟩,
  ⟨581,608,false,15⟩,
  ⟨582,920,true,9⟩,
  ⟨648,583,true,9⟩,
  ⟨656,583,true,9⟩,
  ⟨664,672,false,11⟩,
  ⟨664,583,true,8⟩,
  ⟨736,583,true,9⟩,
  ⟨776,583,true,9⟩,
  ⟨784,583,true,9⟩,
  ⟨792,583,true,19⟩,
  ⟨864,583,true,9⟩,
  ⟨904,583,true,19⟩,
  ⟨912,583,true,9⟩,
  ⟨583,920,true,61⟩,
  ⟨583,992,true,23⟩,
  ⟨920,992,true,9⟩
]
def triFixedProof15_1 : TriFixedProof triFixedMasks15 [] :=
  .leaf triFixedVars15_1 triFixedRows15_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow15, a∈triFixedVars15_1) _ (triFixedLowCover15 _ h hx))
#print axioms triFixedProof15_1
end UnionClosedBoundary.FiniteMask
