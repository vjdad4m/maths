import CardinalityElevenThreeFiveFixed22Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars22_9 : List ℕ := [7, 11, 13, 14, 15, 19, 28, 35, 44, 49, 50, 51, 52, 56, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 92, 97, 98, 99, 100, 104, 108, 112, 113, 114, 115, 116, 120, 124]
private def triFixedRows22_9 : List TriRow := [
  ⟨7,97,false,23⟩,
  ⟨11,97,false,23⟩,
  ⟨13,97,false,23⟩,
  ⟨28,49,false,18⟩,
  ⟨44,97,false,23⟩,
  ⟨52,97,false,23⟩,
  ⟨56,97,false,23⟩,
  ⟨69,83,false,18⟩,
  ⟨70,97,false,23⟩,
  ⟨71,97,false,19⟩,
  ⟨74,97,false,23⟩,
  ⟨75,97,false,19⟩,
  ⟨76,97,false,23⟩,
  ⟨77,97,false,19⟩,
  ⟨78,82,false,19⟩,
  ⟨81,92,false,19⟩,
  ⟨84,97,false,23⟩,
  ⟨88,97,false,23⟩,
  ⟨97,108,false,19⟩,
  ⟨97,116,false,19⟩,
  ⟨97,120,false,19⟩
]
def triFixedProof22_9 : TriFixedProof triFixedMasks22 [(97,true), (98,false), (100,false), (104,false), (112,false)] :=
  .leaf triFixedVars22_9 triFixedRows22_9 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow22, a∈triFixedVars22_9) _ (triFixedLowCover22 _ h hx))
#print axioms triFixedProof22_9
end UnionClosedBoundary.FiniteMask
