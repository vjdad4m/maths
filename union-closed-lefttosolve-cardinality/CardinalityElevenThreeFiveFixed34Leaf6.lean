import CardinalityElevenThreeFiveFixed34Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars34_6 : List ℕ := [25, 26, 28, 41, 42, 44, 49, 50, 52, 56, 57, 58, 60, 73, 74, 76, 81, 82, 84, 88, 89, 90, 92, 97, 98, 100, 104, 105, 106, 108, 112, 113, 114, 116, 120, 121, 122, 124]
private def triFixedRows34_6 : List TriRow := [
  ⟨25,50,false,15⟩,
  ⟨25,52,false,8⟩,
  ⟨26,44,false,18⟩,
  ⟨26,57,false,6⟩,
  ⟨28,41,false,19⟩,
  ⟨28,57,false,4⟩,
  ⟨41,74,false,4⟩,
  ⟨42,76,false,23⟩,
  ⟨44,57,false,6⟩,
  ⟨49,60,false,19⟩,
  ⟨49,116,false,4⟩,
  ⟨50,113,false,8⟩,
  ⟨52,58,false,15⟩,
  ⟨57,58,false,4⟩,
  ⟨73,90,false,2⟩,
  ⟨73,92,false,2⟩,
  ⟨73,108,false,19⟩,
  ⟨74,89,false,19⟩,
  ⟨81,114,false,19⟩,
  ⟨81,116,false,4⟩,
  ⟨90,92,false,17⟩,
  ⟨105,106,false,19⟩,
  ⟨113,116,false,11⟩
]
def triFixedProof34_6 : TriFixedProof triFixedMasks34 [(82,false), (84,false), (97,false), (98,false), (100,false)] :=
  .leaf triFixedVars34_6 triFixedRows34_6 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow34, a∈triFixedVars34_6) _ (triFixedLowCover34 _ h hx))
#print axioms triFixedProof34_6
end UnionClosedBoundary.FiniteMask
