import CardinalityElevenThreeFiveFixed34Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars34_9 : List ℕ := [25, 26, 28, 41, 42, 44, 49, 50, 52, 56, 57, 58, 60, 73, 74, 76, 81, 82, 84, 88, 89, 90, 92, 97, 98, 100, 104, 105, 106, 108, 112, 113, 114, 116, 120, 121, 122, 124]
private def triFixedRows34_9 : List TriRow := [
  ⟨26,49,false,19⟩,
  ⟨41,58,false,19⟩,
  ⟨42,97,false,23⟩,
  ⟨44,97,false,23⟩,
  ⟨50,97,false,23⟩,
  ⟨52,97,false,23⟩,
  ⟨73,90,false,19⟩,
  ⟨74,97,false,23⟩,
  ⟨76,97,false,23⟩,
  ⟨81,92,false,19⟩,
  ⟨82,97,false,23⟩,
  ⟨84,97,false,23⟩,
  ⟨97,106,false,19⟩,
  ⟨97,108,false,19⟩,
  ⟨97,114,false,19⟩,
  ⟨97,116,false,19⟩
]
def triFixedProof34_9 : TriFixedProof triFixedMasks34 [(97,true), (98,false), (100,false)] :=
  .leaf triFixedVars34_9 triFixedRows34_9 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow34, a∈triFixedVars34_9) _ (triFixedLowCover34 _ h hx))
#print axioms triFixedProof34_9
end UnionClosedBoundary.FiniteMask
