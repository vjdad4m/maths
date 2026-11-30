import CardinalityElevenThreeFiveFixed33Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars33_1 : List ℕ := [11, 13, 14, 19, 21, 22, 25, 26, 27, 28, 29, 30, 35, 37, 38, 41, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62]
private def triFixedRows33_1 : List TriRow := [
  ⟨11,21,false,10⟩,
  ⟨11,28,false,4⟩,
  ⟨11,30,false,10⟩,
  ⟨13,42,false,23⟩,
  ⟨14,25,false,23⟩,
  ⟨19,52,false,23⟩,
  ⟨21,26,false,14⟩,
  ⟨22,49,false,4⟩,
  ⟨22,51,false,19⟩,
  ⟨26,29,false,10⟩,
  ⟨27,28,false,19⟩,
  ⟨29,30,false,10⟩,
  ⟨35,44,false,23⟩,
  ⟨37,50,false,23⟩,
  ⟨38,41,false,4⟩,
  ⟨38,53,false,19⟩,
  ⟨41,46,false,19⟩,
  ⟨43,45,false,19⟩,
  ⟨49,54,false,19⟩
]
def triFixedProof33_1 : TriFixedProof triFixedMasks33 [] :=
  .leaf triFixedVars33_1 triFixedRows33_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow33, a∈triFixedVars33_1) _ (triFixedLowCover33 _ h hx))
#print axioms triFixedProof33_1
end UnionClosedBoundary.FiniteMask
