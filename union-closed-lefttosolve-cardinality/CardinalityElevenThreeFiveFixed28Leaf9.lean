import CardinalityElevenThreeFiveFixed28Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars28_9 : List ℕ := [25, 42, 52, 73, 74, 81, 84, 88, 89, 98, 100, 104, 106, 112, 116, 137, 138, 145, 148, 152, 153, 162, 164, 168, 170, 176, 180, 193, 194, 196, 200, 201, 202, 208, 209, 212, 216, 217, 224, 226, 228, 232, 234, 240, 244, 251, 253, 254]
private def triFixedRows28_9 : List TriRow := [
  ⟨25,42,false,23⟩,
  ⟨52,104,false,8⟩,
  ⟨52,168,false,13⟩,
  ⟨73,224,false,23⟩,
  ⟨74,84,false,22⟩,
  ⟨81,224,false,23⟩,
  ⟨88,224,false,23⟩,
  ⟨89,104,false,15⟩,
  ⟨98,116,false,19⟩,
  ⟨100,226,false,19⟩,
  ⟨106,112,false,15⟩,
  ⟨112,168,false,7⟩,
  ⟨137,224,false,23⟩,
  ⟨138,196,false,20⟩,
  ⟨145,224,false,23⟩,
  ⟨148,153,false,18⟩,
  ⟨152,224,false,23⟩,
  ⟨162,180,false,18⟩,
  ⟨164,232,false,15⟩,
  ⟨170,176,false,18⟩,
  ⟨193,240,false,19⟩,
  ⟨194,212,false,19⟩,
  ⟨200,228,false,19⟩,
  ⟨201,224,false,19⟩,
  ⟨202,208,false,19⟩,
  ⟨208,232,false,4⟩,
  ⟨209,224,false,19⟩,
  ⟨216,224,false,19⟩,
  ⟨217,234,true,9⟩,
  ⟨217,244,true,9⟩,
  ⟨234,244,true,9⟩
]
def triFixedProof28_9 : TriFixedProof triFixedMasks28 [(224,true)] :=
  .leaf triFixedVars28_9 triFixedRows28_9 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow28, a∈triFixedVars28_9) _ (triFixedLowCover28 _ h hx))
#print axioms triFixedProof28_9
end UnionClosedBoundary.FiniteMask
