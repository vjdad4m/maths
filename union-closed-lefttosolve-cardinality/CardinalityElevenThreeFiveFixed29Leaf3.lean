import CardinalityElevenThreeFiveFixed29Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars29_3 : List ℕ := [7, 26, 28, 35, 37, 38, 39, 42, 44, 50, 52, 56, 58, 60, 67, 69, 70, 71, 74, 76, 82, 84, 88, 90, 92, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 111, 112, 114, 116, 119, 120, 122, 123, 124, 125, 126, 127]
private def triFixedRows29_3 : List TriRow := [
  ⟨7,26,false,21⟩,
  ⟨7,82,false,23⟩,
  ⟨26,35,false,25⟩,
  ⟨28,38,false,21⟩,
  ⟨28,82,false,23⟩,
  ⟨35,56,false,19⟩,
  ⟨35,122,true,2⟩,
  ⟨37,42,false,44⟩,
  ⟨37,124,true,2⟩,
  ⟨38,56,false,25⟩,
  ⟨39,42,false,2⟩,
  ⟨39,44,false,36⟩,
  ⟨44,98,false,8⟩,
  ⟨44,103,true,2⟩,
  ⟨50,99,false,8⟩,
  ⟨50,102,false,38⟩,
  ⟨52,70,false,6⟩,
  ⟨52,98,false,38⟩,
  ⟨52,103,true,2⟩,
  ⟨58,60,false,38⟩,
  ⟨67,76,false,15⟩,
  ⟨67,84,false,10⟩,
  ⟨67,88,false,21⟩,
  ⟨69,92,false,38⟩,
  ⟨69,116,false,8⟩,
  ⟨70,88,false,17⟩,
  ⟨70,90,false,23⟩,
  ⟨71,84,false,36⟩,
  ⟨74,99,false,22⟩,
  ⟨74,100,false,24⟩,
  ⟨76,90,false,15⟩,
  ⟨76,106,false,16⟩,
  ⟨88,97,false,8⟩,
  ⟨97,120,false,38⟩,
  ⟨99,114,false,8⟩,
  ⟨100,106,false,22⟩,
  ⟨101,108,false,38⟩,
  ⟨114,116,false,30⟩,
  ⟨103,122,true,18⟩,
  ⟨122,124,true,2⟩
]
def triFixedProof29_3 : TriFixedProof triFixedMasks29 [(104,false), (112,false)] :=
  .leaf triFixedVars29_3 triFixedRows29_3 2 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow29, a∈triFixedVars29_3) _ (triFixedLowCover29 _ h hx))
#print axioms triFixedProof29_3
end UnionClosedBoundary.FiniteMask
