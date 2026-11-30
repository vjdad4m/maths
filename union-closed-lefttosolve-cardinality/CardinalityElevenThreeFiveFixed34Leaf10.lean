import CardinalityElevenThreeFiveFixed34Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars34_10 : List ℕ := [25, 26, 28, 41, 42, 44, 49, 50, 52, 56, 57, 58, 60, 73, 74, 76, 81, 82, 84, 88, 89, 90, 92, 97, 98, 100, 104, 105, 106, 108, 112, 113, 114, 116, 120, 121, 122, 124]
private def triFixedRows34_10 : List TriRow := [
  ⟨25,50,false,23⟩,
  ⟨41,98,false,23⟩,
  ⟨42,57,false,19⟩,
  ⟨44,98,false,23⟩,
  ⟨49,98,false,23⟩,
  ⟨52,98,false,23⟩,
  ⟨73,98,false,23⟩,
  ⟨74,89,false,19⟩,
  ⟨76,98,false,23⟩,
  ⟨81,98,false,23⟩,
  ⟨82,92,false,19⟩,
  ⟨84,98,false,23⟩,
  ⟨97,114,false,19⟩,
  ⟨98,105,false,19⟩,
  ⟨98,108,false,19⟩,
  ⟨98,113,false,19⟩,
  ⟨98,116,false,19⟩
]
def triFixedProof34_10 : TriFixedProof triFixedMasks34 [(98,true), (100,false)] :=
  .leaf triFixedVars34_10 triFixedRows34_10 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow34, a∈triFixedVars34_10) _ (triFixedLowCover34 _ h hx))
#print axioms triFixedProof34_10
end UnionClosedBoundary.FiniteMask
