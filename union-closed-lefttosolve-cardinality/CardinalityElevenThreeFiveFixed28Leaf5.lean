import CardinalityElevenThreeFiveFixed28Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars28_5 : List ℕ := [25, 42, 52, 73, 74, 81, 84, 88, 89, 98, 100, 104, 106, 112, 116, 123, 125, 126, 137, 138, 145, 148, 152, 153, 162, 164, 168, 170, 176, 180, 187, 189, 190, 193, 194, 196, 200, 201, 202, 208, 209, 212, 216, 217, 219, 221, 222, 224, 226, 228, 232, 234, 235, 238, 240, 243, 244, 245, 246, 249, 250, 251, 252, 253, 254]
private def triFixedRows28_5 : List TriRow := [
  ⟨25,138,false,46⟩,
  ⟨42,52,false,10⟩,
  ⟨42,84,true,2⟩,
  ⟨42,112,false,34⟩,
  ⟨52,73,true,2⟩,
  ⟨52,98,false,34⟩,
  ⟨73,84,false,34⟩,
  ⟨73,98,false,10⟩,
  ⟨74,84,false,7⟩,
  ⟨74,89,false,28⟩,
  ⟨74,100,false,8⟩,
  ⟨74,212,true,2⟩,
  ⟨81,116,false,38⟩,
  ⟨81,240,false,7⟩,
  ⟨84,209,false,3⟩,
  ⟨88,148,false,46⟩,
  ⟨89,98,true,2⟩,
  ⟨89,104,false,8⟩,
  ⟨100,106,false,38⟩,
  ⟨104,216,false,36⟩,
  ⟨104,217,true,2⟩,
  ⟨112,193,false,12⟩,
  ⟨137,202,false,38⟩,
  ⟨137,232,false,8⟩,
  ⟨145,162,false,46⟩,
  ⟨152,164,false,22⟩,
  ⟨152,170,false,22⟩,
  ⟨152,234,true,2⟩,
  ⟨153,168,false,12⟩,
  ⟨153,170,true,2⟩,
  ⟨153,176,false,22⟩,
  ⟨153,180,true,2⟩,
  ⟨164,226,false,22⟩,
  ⟨164,234,true,2⟩,
  ⟨168,180,false,34⟩,
  ⟨170,176,false,12⟩,
  ⟨170,180,true,2⟩,
  ⟨176,226,false,12⟩,
  ⟨193,212,false,34⟩,
  ⟨194,201,false,6⟩,
  ⟨194,228,false,38⟩,
  ⟨194,217,true,2⟩,
  ⟨201,232,false,30⟩,
  ⟨201,234,true,2⟩,
  ⟨209,226,true,2⟩,
  ⟨209,240,false,31⟩,
  ⟨209,244,true,2⟩,
  ⟨212,217,true,2⟩,
  ⟨216,244,true,2⟩,
  ⟨226,244,true,2⟩,
  ⟨217,234,true,18⟩,
  ⟨217,244,true,18⟩,
  ⟨234,244,true,18⟩
]
def triFixedProof28_5 : TriFixedProof triFixedMasks28 [(196,false), (200,false), (208,false), (224,false)] :=
  .leaf triFixedVars28_5 triFixedRows28_5 2 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow28, a∈triFixedVars28_5) _ (triFixedLowCover28 _ h hx))
#print axioms triFixedProof28_5
end UnionClosedBoundary.FiniteMask
