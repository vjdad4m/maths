import CardinalityElevenThreeFiveFixed28Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars28_8 : List ℕ := [25, 42, 52, 73, 74, 81, 84, 88, 89, 98, 100, 104, 106, 112, 116, 137, 138, 145, 148, 152, 153, 162, 164, 168, 170, 176, 180, 193, 194, 196, 200, 201, 202, 208, 209, 212, 216, 217, 224, 226, 228, 232, 234, 240, 244, 251, 253, 254]
private def triFixedRows28_8 : List TriRow := [
  ⟨25,42,false,21⟩,
  ⟨52,145,false,18⟩,
  ⟨73,100,false,12⟩,
  ⟨73,194,false,6⟩,
  ⟨74,208,false,23⟩,
  ⟨81,116,false,18⟩,
  ⟨84,89,false,18⟩,
  ⟨88,106,false,19⟩,
  ⟨98,208,false,23⟩,
  ⟨100,194,false,10⟩,
  ⟨104,208,false,23⟩,
  ⟨112,200,false,23⟩,
  ⟨137,148,false,23⟩,
  ⟨138,208,false,23⟩,
  ⟨152,180,false,12⟩,
  ⟨152,240,false,6⟩,
  ⟨153,176,false,18⟩,
  ⟨162,208,false,23⟩,
  ⟨164,170,false,17⟩,
  ⟨168,208,false,23⟩,
  ⟨193,228,false,18⟩,
  ⟨196,201,false,17⟩,
  ⟨196,209,false,5⟩,
  ⟨202,208,false,19⟩,
  ⟨208,226,false,19⟩,
  ⟨208,232,false,19⟩,
  ⟨209,212,false,13⟩,
  ⟨216,240,false,12⟩,
  ⟨217,234,true,9⟩,
  ⟨217,244,true,9⟩,
  ⟨234,244,true,9⟩
]
def triFixedProof28_8 : TriFixedProof triFixedMasks28 [(208,true), (224,false)] :=
  .leaf triFixedVars28_8 triFixedRows28_8 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow28, a∈triFixedVars28_8) _ (triFixedLowCover28 _ h hx))
#print axioms triFixedProof28_8
end UnionClosedBoundary.FiniteMask
