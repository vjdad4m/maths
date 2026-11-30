import CardinalityElevenThreeFiveFixed29Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars29_4 : List ℕ := [7, 26, 28, 35, 37, 38, 39, 42, 44, 50, 52, 56, 58, 60, 67, 69, 70, 71, 74, 76, 82, 84, 88, 90, 92, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 112, 114, 116, 120, 122, 124, 127]
private def triFixedRows29_4 : List TriRow := [
  ⟨26,44,false,20⟩,
  ⟨28,58,false,19⟩,
  ⟨35,104,false,23⟩,
  ⟨37,104,false,23⟩,
  ⟨38,104,false,23⟩,
  ⟨39,52,false,16⟩,
  ⟨42,60,false,16⟩,
  ⟨50,100,false,19⟩,
  ⟨67,104,false,23⟩,
  ⟨69,104,false,23⟩,
  ⟨70,104,false,23⟩,
  ⟨71,74,false,19⟩,
  ⟨76,98,false,23⟩,
  ⟨82,92,false,19⟩,
  ⟨84,90,false,19⟩,
  ⟨97,120,false,19⟩,
  ⟨99,104,false,19⟩,
  ⟨101,104,false,19⟩,
  ⟨102,104,false,19⟩,
  ⟨106,108,false,15⟩,
  ⟨114,116,false,18⟩,
  ⟨103,122,true,9⟩
]
def triFixedProof29_4 : TriFixedProof triFixedMasks29 [(104,true), (112,false)] :=
  .leaf triFixedVars29_4 triFixedRows29_4 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow29, a∈triFixedVars29_4) _ (triFixedLowCover29 _ h hx))
#print axioms triFixedProof29_4
end UnionClosedBoundary.FiniteMask
