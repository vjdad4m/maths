import CardinalityElevenThreeFiveFixed31Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars31_8 : List ℕ := [35, 52, 56, 67, 84, 88, 97, 98, 99, 100, 104, 112, 116, 120, 131, 148, 152, 161, 162, 163, 164, 168, 176, 180, 184, 193, 194, 195, 196, 200, 208, 212, 216, 224, 225, 226, 227, 228, 232, 240, 244, 248]
private def triFixedRows31_8 : List TriRow := [
  ⟨35,56,false,23⟩,
  ⟨52,88,false,23⟩,
  ⟨67,200,false,23⟩,
  ⟨84,200,false,23⟩,
  ⟨97,200,false,23⟩,
  ⟨98,200,false,23⟩,
  ⟨100,200,false,23⟩,
  ⟨104,116,false,19⟩,
  ⟨131,200,false,23⟩,
  ⟨148,200,false,23⟩,
  ⟨161,200,false,23⟩,
  ⟨162,200,false,23⟩,
  ⟨163,168,false,17⟩,
  ⟨164,200,false,23⟩,
  ⟨176,193,false,22⟩,
  ⟨195,200,false,19⟩,
  ⟨196,232,false,19⟩,
  ⟨200,212,false,19⟩,
  ⟨200,225,false,19⟩,
  ⟨200,226,false,19⟩,
  ⟨200,228,false,19⟩
]
def triFixedProof31_8 : TriFixedProof triFixedMasks31 [(200,true), (208,false)] :=
  .leaf triFixedVars31_8 triFixedRows31_8 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow31, a∈triFixedVars31_8) _ (triFixedLowCover31 _ h hx))
#print axioms triFixedProof31_8
end UnionClosedBoundary.FiniteMask
