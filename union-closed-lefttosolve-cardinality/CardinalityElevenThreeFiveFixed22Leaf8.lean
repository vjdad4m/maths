import CardinalityElevenThreeFiveFixed22Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars22_8 : List ℕ := [7, 11, 13, 14, 15, 19, 28, 35, 44, 49, 50, 51, 52, 56, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 92, 97, 98, 99, 100, 104, 108, 112, 113, 114, 115, 116, 120, 124]
private def triFixedRows22_8 : List TriRow := [
  ⟨7,44,false,23⟩,
  ⟨11,88,false,23⟩,
  ⟨13,88,false,23⟩,
  ⟨14,88,false,23⟩,
  ⟨19,88,false,23⟩,
  ⟨49,88,false,23⟩,
  ⟨50,88,false,23⟩,
  ⟨51,52,false,19⟩,
  ⟨67,88,false,23⟩,
  ⟨69,88,false,23⟩,
  ⟨70,88,false,23⟩,
  ⟨74,84,false,20⟩,
  ⟨75,88,false,19⟩,
  ⟨77,88,false,19⟩,
  ⟨78,88,false,19⟩,
  ⟨81,92,false,19⟩,
  ⟨82,120,false,19⟩,
  ⟨83,88,false,19⟩,
  ⟨88,113,false,19⟩,
  ⟨88,114,false,19⟩
]
def triFixedProof22_8 : TriFixedProof triFixedMasks22 [(88,true), (97,false), (98,false), (100,false), (104,false), (112,false)] :=
  .leaf triFixedVars22_8 triFixedRows22_8 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow22, a∈triFixedVars22_8) _ (triFixedLowCover22 _ h hx))
#print axioms triFixedProof22_8
end UnionClosedBoundary.FiniteMask
