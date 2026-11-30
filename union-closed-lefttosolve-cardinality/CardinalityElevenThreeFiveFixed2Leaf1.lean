import CardinalityElevenThreeFiveFixed2Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars2_1 : List ℕ := [7, 11, 13, 14, 15, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 208, 224, 255, 336, 352, 383, 400, 416, 447, 448, 464, 480, 495, 592, 608, 639, 656, 672, 703, 704, 720, 736, 751, 784, 800, 831, 832, 848, 864, 879, 896, 912, 928, 943, 960, 976, 987, 989, 990, 992, 1007, 1011, 1013, 1014, 1017, 1018, 1020]
private def triFixedRows2_1 : List TriRow := [
  ⟨11,976,true,23⟩,
  ⟨13,976,true,23⟩,
  ⟨14,976,true,23⟩,
  ⟨35,976,true,23⟩,
  ⟨37,976,true,23⟩,
  ⟨38,976,true,23⟩,
  ⟨41,976,true,23⟩,
  ⟨42,976,true,23⟩,
  ⟨44,976,true,23⟩,
  ⟨208,47,true,23⟩,
  ⟨336,47,true,23⟩,
  ⟨400,47,true,23⟩,
  ⟨448,47,true,23⟩,
  ⟨592,47,true,23⟩,
  ⟨656,47,true,23⟩,
  ⟨704,47,true,23⟩,
  ⟨784,47,true,23⟩,
  ⟨832,47,true,23⟩,
  ⟨896,47,true,23⟩,
  ⟨47,992,true,61⟩
]
def triFixedProof2_1 : TriFixedProof triFixedMasks2 [] :=
  .leaf triFixedVars2_1 triFixedRows2_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow2, a∈triFixedVars2_1) _ (triFixedLowCover2 _ h hx))
#print axioms triFixedProof2_1
end UnionClosedBoundary.FiniteMask
