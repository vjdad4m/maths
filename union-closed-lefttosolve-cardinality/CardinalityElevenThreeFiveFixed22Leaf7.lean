import CardinalityElevenThreeFiveFixed22Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars22_7 : List ℕ := [7, 11, 13, 14, 15, 19, 28, 35, 44, 49, 50, 51, 52, 56, 60, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 92, 95, 97, 98, 99, 100, 104, 108, 111, 112, 113, 114, 115, 116, 120, 123, 124, 125, 126, 127]
private def triFixedRows22_7 : List TriRow := [
  ⟨7,82,false,3⟩,
  ⟨7,83,false,19⟩,
  ⟨11,49,false,4⟩,
  ⟨11,99,false,19⟩,
  ⟨13,52,false,22⟩,
  ⟨14,19,false,22⟩,
  ⟨15,35,false,2⟩,
  ⟨15,44,false,16⟩,
  ⟨19,79,true,1⟩,
  ⟨28,74,false,23⟩,
  ⟨35,71,false,19⟩,
  ⟨35,79,true,1⟩,
  ⟨44,77,false,7⟩,
  ⟨49,60,false,19⟩,
  ⟨50,70,false,23⟩,
  ⟨51,56,false,19⟩,
  ⟨56,73,false,3⟩,
  ⟨67,84,false,23⟩,
  ⟨69,92,false,10⟩,
  ⟨69,113,false,13⟩,
  ⟨73,113,false,4⟩,
  ⟨73,120,false,16⟩,
  ⟨75,82,false,19⟩,
  ⟨76,81,false,22⟩,
  ⟨76,82,false,1⟩,
  ⟨77,81,false,1⟩,
  ⟨77,92,false,9⟩,
  ⟨77,108,false,1⟩,
  ⟨77,124,true,1⟩,
  ⟨78,108,false,18⟩,
  ⟨78,124,true,1⟩,
  ⟨113,120,false,2⟩,
  ⟨114,116,false,19⟩,
  ⟨120,115,true,1⟩,
  ⟨79,115,true,9⟩
]
def triFixedProof22_7 : TriFixedProof triFixedMasks22 [(88,false), (97,false), (98,false), (100,false), (104,false), (112,false)] :=
  .leaf triFixedVars22_7 triFixedRows22_7 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow22, a∈triFixedVars22_7) _ (triFixedLowCover22 _ h hx))
#print axioms triFixedProof22_7
end UnionClosedBoundary.FiniteMask
