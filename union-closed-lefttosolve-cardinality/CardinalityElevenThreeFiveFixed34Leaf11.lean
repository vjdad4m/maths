import CardinalityElevenThreeFiveFixed34Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars34_11 : List ℕ := [25, 26, 28, 41, 42, 44, 49, 50, 52, 56, 57, 58, 60, 73, 74, 76, 81, 82, 84, 88, 89, 90, 92, 97, 98, 100, 104, 105, 106, 108, 112, 113, 114, 116, 120, 121, 122, 124]
private def triFixedRows34_11 : List TriRow := [
  ⟨25,60,false,19⟩,
  ⟨26,44,false,23⟩,
  ⟨28,58,false,19⟩,
  ⟨41,100,false,23⟩,
  ⟨42,100,false,23⟩,
  ⟨49,100,false,23⟩,
  ⟨50,100,false,23⟩,
  ⟨73,100,false,23⟩,
  ⟨74,100,false,23⟩,
  ⟨76,89,false,15⟩,
  ⟨81,100,false,23⟩,
  ⟨82,100,false,23⟩,
  ⟨84,97,false,15⟩,
  ⟨90,92,false,19⟩,
  ⟨98,108,false,19⟩,
  ⟨100,105,false,19⟩,
  ⟨100,106,false,19⟩,
  ⟨100,113,false,19⟩,
  ⟨100,114,false,19⟩
]
def triFixedProof34_11 : TriFixedProof triFixedMasks34 [(100,true)] :=
  .leaf triFixedVars34_11 triFixedRows34_11 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow34, a∈triFixedVars34_11) _ (triFixedLowCover34 _ h hx))
#print axioms triFixedProof34_11
end UnionClosedBoundary.FiniteMask
