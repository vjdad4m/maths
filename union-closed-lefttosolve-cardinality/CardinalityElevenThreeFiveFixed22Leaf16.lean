import CardinalityElevenThreeFiveFixed22Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars22_16 : List ℕ := [7, 11, 13, 14, 15, 19, 28, 35, 44, 49, 50, 51, 52, 56, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 92, 95, 97, 98, 99, 100, 104, 108, 111, 112, 113, 114, 115, 116, 119, 120, 123, 124, 125, 126, 127]
private def triFixedRows22_16 : List TriRow := [
  ⟨7,28,false,19⟩,
  ⟨7,82,false,4⟩,
  ⟨11,44,false,14⟩,
  ⟨11,51,false,10⟩,
  ⟨13,49,false,14⟩,
  ⟨13,60,false,10⟩,
  ⟨14,52,false,22⟩,
  ⟨15,19,false,19⟩,
  ⟨19,28,false,4⟩,
  ⟨35,44,false,10⟩,
  ⟨35,56,false,14⟩,
  ⟨49,60,false,10⟩,
  ⟨50,84,false,4⟩,
  ⟨50,120,false,18⟩,
  ⟨50,124,true,1⟩,
  ⟨51,52,false,1⟩,
  ⟨51,56,false,8⟩,
  ⟨56,81,false,2⟩,
  ⟨67,88,false,23⟩,
  ⟨69,112,false,23⟩,
  ⟨70,112,false,23⟩,
  ⟨71,83,false,19⟩,
  ⟨73,112,false,23⟩,
  ⟨74,112,false,23⟩,
  ⟨75,81,false,1⟩,
  ⟨75,99,false,18⟩,
  ⟨76,82,false,18⟩,
  ⟨76,97,false,5⟩,
  ⟨77,81,false,1⟩,
  ⟨77,97,false,18⟩,
  ⟨78,108,false,19⟩,
  ⟨81,92,false,19⟩,
  ⟨82,79,true,1⟩,
  ⟨84,114,false,19⟩,
  ⟨99,79,true,1⟩,
  ⟨112,79,true,9⟩,
  ⟨113,116,false,18⟩,
  ⟨113,124,true,1⟩,
  ⟨116,115,true,1⟩,
  ⟨120,115,true,1⟩
]
def triFixedProof22_16 : TriFixedProof triFixedMasks22 [(98,false), (100,false), (104,false), (112,true)] :=
  .leaf triFixedVars22_16 triFixedRows22_16 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow22, a∈triFixedVars22_16) _ (triFixedLowCover22 _ h hx))
#print axioms triFixedProof22_16
end UnionClosedBoundary.FiniteMask
