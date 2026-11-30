import CardinalityElevenThreeFiveFixed34Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars34_8 : List ℕ := [25, 26, 28, 41, 42, 44, 49, 50, 52, 56, 57, 58, 60, 73, 74, 76, 81, 82, 84, 88, 89, 90, 92, 97, 98, 100, 104, 105, 106, 108, 112, 113, 114, 116, 120, 121, 122, 124]
private def triFixedRows34_8 : List TriRow := [
  ⟨25,84,false,23⟩,
  ⟨26,84,false,23⟩,
  ⟨28,42,false,23⟩,
  ⟨49,84,false,23⟩,
  ⟨50,84,false,23⟩,
  ⟨52,57,false,19⟩,
  ⟨58,60,false,19⟩,
  ⟨73,84,false,23⟩,
  ⟨74,84,false,23⟩,
  ⟨81,116,false,19⟩,
  ⟨82,92,false,19⟩,
  ⟨84,89,false,19⟩,
  ⟨84,90,false,19⟩,
  ⟨84,113,false,19⟩,
  ⟨84,114,false,19⟩
]
def triFixedProof34_8 : TriFixedProof triFixedMasks34 [(84,true), (97,false), (98,false), (100,false)] :=
  .leaf triFixedVars34_8 triFixedRows34_8 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow34, a∈triFixedVars34_8) _ (triFixedLowCover34 _ h hx))
#print axioms triFixedProof34_8
end UnionClosedBoundary.FiniteMask
