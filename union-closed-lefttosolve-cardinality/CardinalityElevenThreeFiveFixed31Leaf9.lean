import CardinalityElevenThreeFiveFixed31Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars31_9 : List ℕ := [35, 52, 56, 67, 84, 88, 97, 98, 99, 100, 104, 112, 116, 120, 131, 148, 152, 161, 162, 163, 164, 168, 176, 180, 184, 193, 194, 195, 196, 200, 208, 212, 216, 224, 225, 226, 227, 228, 232, 240, 244, 248, 251]
private def triFixedRows31_9 : List TriRow := [
  ⟨35,176,false,23⟩,
  ⟨52,88,false,22⟩,
  ⟨56,116,false,19⟩,
  ⟨67,208,false,23⟩,
  ⟨84,120,false,19⟩,
  ⟨97,208,false,23⟩,
  ⟨98,208,false,23⟩,
  ⟨99,104,false,18⟩,
  ⟨100,200,false,23⟩,
  ⟨112,194,false,20⟩,
  ⟨131,208,false,23⟩,
  ⟨148,184,false,16⟩,
  ⟨152,180,false,17⟩,
  ⟨161,208,false,23⟩,
  ⟨162,208,false,23⟩,
  ⟨163,164,false,18⟩,
  ⟨168,228,false,19⟩,
  ⟨193,240,false,19⟩,
  ⟨195,208,false,19⟩,
  ⟨196,232,false,19⟩,
  ⟨208,225,false,19⟩,
  ⟨208,226,false,19⟩,
  ⟨212,216,false,11⟩,
  ⟨227,248,true,9⟩
]
def triFixedProof31_9 : TriFixedProof triFixedMasks31 [(208,true)] :=
  .leaf triFixedVars31_9 triFixedRows31_9 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow31, a∈triFixedVars31_9) _ (triFixedLowCover31 _ h hx))
#print axioms triFixedProof31_9
end UnionClosedBoundary.FiniteMask
