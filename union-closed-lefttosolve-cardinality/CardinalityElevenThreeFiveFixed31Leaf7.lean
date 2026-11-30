import CardinalityElevenThreeFiveFixed31Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars31_7 : List ℕ := [35, 52, 56, 67, 84, 88, 97, 98, 99, 100, 104, 112, 116, 120, 131, 148, 152, 161, 162, 163, 164, 168, 176, 180, 184, 193, 194, 195, 196, 200, 208, 212, 216, 224, 225, 226, 227, 228, 232, 240, 244, 248]
private def triFixedRows31_7 : List TriRow := [
  ⟨35,176,false,20⟩,
  ⟨52,120,false,19⟩,
  ⟨67,196,false,23⟩,
  ⟨88,196,false,23⟩,
  ⟨97,196,false,23⟩,
  ⟨98,196,false,23⟩,
  ⟨104,196,false,23⟩,
  ⟨131,196,false,23⟩,
  ⟨148,184,false,19⟩,
  ⟨152,196,false,23⟩,
  ⟨161,196,false,23⟩,
  ⟨162,196,false,23⟩,
  ⟨168,196,false,23⟩,
  ⟨193,212,false,19⟩,
  ⟨194,228,false,19⟩,
  ⟨195,196,false,19⟩,
  ⟨196,216,false,19⟩,
  ⟨196,225,false,19⟩,
  ⟨196,226,false,19⟩,
  ⟨196,232,false,19⟩
]
def triFixedProof31_7 : TriFixedProof triFixedMasks31 [(196,true), (200,false), (208,false)] :=
  .leaf triFixedVars31_7 triFixedRows31_7 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow31, a∈triFixedVars31_7) _ (triFixedLowCover31 _ h hx))
#print axioms triFixedProof31_7
end UnionClosedBoundary.FiniteMask
