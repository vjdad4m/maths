import CardinalityElevenThreeFiveFixed22Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars22_19 : List ℕ := [7, 11, 13, 14, 15, 19, 28, 35, 44, 49, 50, 51, 52, 56, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 92, 97, 98, 99, 100, 104, 108, 112, 113, 114, 115, 116, 120, 124]
private def triFixedRows22_19 : List TriRow := [
  ⟨7,28,false,23⟩,
  ⟨11,104,false,23⟩,
  ⟨13,104,false,23⟩,
  ⟨14,104,false,23⟩,
  ⟨19,84,false,23⟩,
  ⟨35,104,false,23⟩,
  ⟨49,104,false,23⟩,
  ⟨50,104,false,23⟩,
  ⟨51,52,false,19⟩,
  ⟨67,104,false,23⟩,
  ⟨69,104,false,23⟩,
  ⟨70,104,false,23⟩,
  ⟨71,100,false,19⟩,
  ⟨73,112,false,23⟩,
  ⟨74,112,false,23⟩,
  ⟨75,104,false,19⟩,
  ⟨77,104,false,19⟩,
  ⟨78,104,false,19⟩,
  ⟨81,104,false,23⟩,
  ⟨82,104,false,23⟩,
  ⟨83,88,false,19⟩,
  ⟨97,108,false,19⟩,
  ⟨99,104,false,19⟩,
  ⟨104,113,false,19⟩,
  ⟨104,114,false,19⟩
]
def triFixedProof22_19 : TriFixedProof triFixedMasks22 [(104,true), (112,true)] :=
  .leaf triFixedVars22_19 triFixedRows22_19 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow22, a∈triFixedVars22_19) _ (triFixedLowCover22 _ h hx))
#print axioms triFixedProof22_19
end UnionClosedBoundary.FiniteMask
