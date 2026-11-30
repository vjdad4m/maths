import CardinalityElevenThreeFiveFixed13Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars13_1 : List ℕ := [7, 11, 13, 14, 15, 208, 224, 336, 352, 400, 416, 448, 464, 480, 515, 517, 518, 519, 521, 522, 523, 524, 525, 526, 527, 592, 608, 656, 672, 704, 720, 735, 736, 751, 784, 800, 832, 848, 863, 864, 879, 896, 912, 927, 928, 943, 960, 976, 983, 987, 989, 990, 991, 992, 999, 1003, 1005, 1006, 1007]
private def triFixedRows13_1 : List TriRow := [
  ⟨7,976,true,16⟩,
  ⟨11,976,true,21⟩,
  ⟨13,976,true,21⟩,
  ⟨14,992,true,17⟩,
  ⟨208,527,true,23⟩,
  ⟨336,527,true,23⟩,
  ⟨352,527,true,23⟩,
  ⟨400,480,false,19⟩,
  ⟨517,704,false,14⟩,
  ⟨519,992,true,19⟩,
  ⟨523,992,true,17⟩,
  ⟨525,992,true,17⟩,
  ⟨526,976,true,19⟩,
  ⟨592,800,false,14⟩,
  ⟨608,656,false,14⟩,
  ⟨672,720,false,14⟩,
  ⟨736,527,true,19⟩,
  ⟨848,864,false,19⟩,
  ⟨912,527,true,19⟩,
  ⟨928,527,true,19⟩,
  ⟨527,976,true,61⟩,
  ⟨527,992,true,61⟩
]
def triFixedProof13_1 : TriFixedProof triFixedMasks13 [] :=
  .leaf triFixedVars13_1 triFixedRows13_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow13, a∈triFixedVars13_1) _ (triFixedLowCover13 _ h hx))
#print axioms triFixedProof13_1
end UnionClosedBoundary.FiniteMask
