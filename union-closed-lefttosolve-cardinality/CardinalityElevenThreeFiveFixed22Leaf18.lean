import CardinalityElevenThreeFiveFixed22Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars22_18 : List ℕ := [7, 11, 13, 14, 15, 19, 28, 35, 44, 49, 50, 51, 52, 56, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 92, 97, 98, 99, 100, 104, 108, 112, 113, 114, 115, 116, 120, 124]
private def triFixedRows22_18 : List TriRow := [
  ⟨7,100,false,23⟩,
  ⟨11,28,false,23⟩,
  ⟨13,100,false,23⟩,
  ⟨14,100,false,23⟩,
  ⟨19,56,false,22⟩,
  ⟨35,100,false,23⟩,
  ⟨49,100,false,23⟩,
  ⟨50,100,false,23⟩,
  ⟨67,100,false,23⟩,
  ⟨69,112,false,23⟩,
  ⟨70,112,false,23⟩,
  ⟨71,100,false,19⟩,
  ⟨73,100,false,23⟩,
  ⟨74,100,false,23⟩,
  ⟨75,88,false,19⟩,
  ⟨77,100,false,19⟩,
  ⟨78,100,false,19⟩,
  ⟨81,100,false,23⟩,
  ⟨82,100,false,23⟩,
  ⟨83,84,false,19⟩,
  ⟨98,120,false,19⟩,
  ⟨99,100,false,19⟩,
  ⟨100,113,false,19⟩,
  ⟨100,114,false,19⟩
]
def triFixedProof22_18 : TriFixedProof triFixedMasks22 [(100,true), (104,false), (112,true)] :=
  .leaf triFixedVars22_18 triFixedRows22_18 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow22, a∈triFixedVars22_18) _ (triFixedLowCover22 _ h hx))
#print axioms triFixedProof22_18
end UnionClosedBoundary.FiniteMask
