import CardinalityElevenThreeFiveFixed22Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars22_11 : List ℕ := [7, 11, 13, 14, 15, 19, 28, 35, 44, 49, 50, 51, 52, 56, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 92, 97, 98, 99, 100, 104, 108, 112, 113, 114, 115, 116, 120, 124]
private def triFixedRows22_11 : List TriRow := [
  ⟨7,100,false,23⟩,
  ⟨13,100,false,23⟩,
  ⟨14,100,false,23⟩,
  ⟨15,28,false,19⟩,
  ⟨35,100,false,23⟩,
  ⟨49,100,false,23⟩,
  ⟨50,100,false,23⟩,
  ⟨51,52,false,19⟩,
  ⟨67,100,false,23⟩,
  ⟨69,116,false,19⟩,
  ⟨71,100,false,19⟩,
  ⟨73,100,false,23⟩,
  ⟨74,100,false,23⟩,
  ⟨75,88,false,19⟩,
  ⟨77,100,false,19⟩,
  ⟨78,100,false,19⟩,
  ⟨81,100,false,23⟩,
  ⟨82,100,false,23⟩,
  ⟨83,84,false,19⟩,
  ⟨97,108,false,19⟩,
  ⟨98,120,false,18⟩,
  ⟨99,100,false,19⟩,
  ⟨100,113,false,19⟩,
  ⟨100,114,false,19⟩
]
def triFixedProof22_11 : TriFixedProof triFixedMasks22 [(100,true), (104,false), (112,false)] :=
  .leaf triFixedVars22_11 triFixedRows22_11 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow22, a∈triFixedVars22_11) _ (triFixedLowCover22 _ h hx))
#print axioms triFixedProof22_11
end UnionClosedBoundary.FiniteMask
