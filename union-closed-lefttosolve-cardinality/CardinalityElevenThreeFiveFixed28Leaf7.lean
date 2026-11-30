import CardinalityElevenThreeFiveFixed28Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars28_7 : List ℕ := [25, 42, 52, 73, 74, 81, 84, 88, 89, 98, 100, 104, 106, 112, 116, 137, 138, 145, 148, 152, 153, 162, 164, 168, 170, 176, 180, 193, 194, 196, 200, 201, 202, 208, 209, 212, 216, 217, 224, 226, 228, 232, 234, 240, 244, 251, 253, 254]
private def triFixedRows28_7 : List TriRow := [
  ⟨25,138,false,23⟩,
  ⟨42,88,false,14⟩,
  ⟨52,152,false,11⟩,
  ⟨73,232,false,15⟩,
  ⟨74,81,false,19⟩,
  ⟨84,200,false,23⟩,
  ⟨88,106,false,9⟩,
  ⟨89,104,false,18⟩,
  ⟨98,116,false,19⟩,
  ⟨100,200,false,23⟩,
  ⟨112,200,false,23⟩,
  ⟨137,170,false,18⟩,
  ⟨145,162,false,23⟩,
  ⟨148,200,false,23⟩,
  ⟨152,180,false,11⟩,
  ⟨153,168,false,17⟩,
  ⟨164,200,false,23⟩,
  ⟨176,200,false,23⟩,
  ⟨193,226,false,15⟩,
  ⟨194,201,false,19⟩,
  ⟨196,209,false,18⟩,
  ⟨200,212,false,19⟩,
  ⟨200,228,false,19⟩,
  ⟨200,240,false,19⟩,
  ⟨202,216,false,18⟩,
  ⟨217,234,true,9⟩,
  ⟨217,244,true,9⟩,
  ⟨234,244,true,9⟩
]
def triFixedProof28_7 : TriFixedProof triFixedMasks28 [(200,true), (208,false), (224,false)] :=
  .leaf triFixedVars28_7 triFixedRows28_7 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow28, a∈triFixedVars28_7) _ (triFixedLowCover28 _ h hx))
#print axioms triFixedProof28_7
end UnionClosedBoundary.FiniteMask
