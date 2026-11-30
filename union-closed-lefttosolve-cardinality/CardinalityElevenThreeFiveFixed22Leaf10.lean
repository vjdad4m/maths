import CardinalityElevenThreeFiveFixed22Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars22_10 : List ℕ := [7, 11, 13, 14, 15, 19, 28, 35, 44, 49, 50, 51, 52, 56, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 92, 97, 98, 99, 100, 104, 108, 112, 113, 114, 115, 116, 120, 124]
private def triFixedRows22_10 : List TriRow := [
  ⟨7,98,false,23⟩,
  ⟨11,98,false,23⟩,
  ⟨13,19,false,23⟩,
  ⟨14,98,false,23⟩,
  ⟨44,98,false,23⟩,
  ⟨52,98,false,23⟩,
  ⟨56,98,false,23⟩,
  ⟨69,98,false,23⟩,
  ⟨70,81,false,22⟩,
  ⟨71,98,false,19⟩,
  ⟨73,98,false,23⟩,
  ⟨74,99,false,19⟩,
  ⟨75,98,false,19⟩,
  ⟨76,98,false,23⟩,
  ⟨77,97,false,19⟩,
  ⟨78,98,false,19⟩,
  ⟨82,92,false,19⟩,
  ⟨84,98,false,23⟩,
  ⟨88,98,false,23⟩,
  ⟨98,108,false,19⟩,
  ⟨98,116,false,19⟩,
  ⟨98,120,false,19⟩
]
def triFixedProof22_10 : TriFixedProof triFixedMasks22 [(98,true), (100,false), (104,false), (112,false)] :=
  .leaf triFixedVars22_10 triFixedRows22_10 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow22, a∈triFixedVars22_10) _ (triFixedLowCover22 _ h hx))
#print axioms triFixedProof22_10
end UnionClosedBoundary.FiniteMask
