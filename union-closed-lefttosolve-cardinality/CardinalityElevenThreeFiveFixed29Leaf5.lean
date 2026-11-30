import CardinalityElevenThreeFiveFixed29Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars29_5 : List ℕ := [7, 26, 28, 35, 37, 38, 39, 42, 44, 50, 52, 56, 58, 60, 67, 69, 70, 71, 74, 76, 82, 84, 88, 90, 92, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 112, 114, 116, 120, 122, 124, 127]
private def triFixedRows29_5 : List TriRow := [
  ⟨7,44,false,23⟩,
  ⟨26,52,false,23⟩,
  ⟨28,42,false,23⟩,
  ⟨35,112,false,23⟩,
  ⟨37,112,false,23⟩,
  ⟨38,112,false,23⟩,
  ⟨39,50,false,18⟩,
  ⟨58,60,false,19⟩,
  ⟨67,112,false,23⟩,
  ⟨69,112,false,23⟩,
  ⟨70,112,false,23⟩,
  ⟨71,74,false,12⟩,
  ⟨74,84,false,12⟩,
  ⟨76,90,false,19⟩,
  ⟨82,92,false,19⟩,
  ⟨97,120,false,19⟩,
  ⟨98,108,false,19⟩,
  ⟨99,112,false,19⟩,
  ⟨100,106,false,19⟩,
  ⟨101,112,false,19⟩,
  ⟨102,112,false,19⟩,
  ⟨114,116,false,15⟩,
  ⟨103,122,true,9⟩
]
def triFixedProof29_5 : TriFixedProof triFixedMasks29 [(112,true)] :=
  .leaf triFixedVars29_5 triFixedRows29_5 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow29, a∈triFixedVars29_5) _ (triFixedLowCover29 _ h hx))
#print axioms triFixedProof29_5
end UnionClosedBoundary.FiniteMask
