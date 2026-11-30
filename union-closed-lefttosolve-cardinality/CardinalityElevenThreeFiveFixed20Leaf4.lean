import CardinalityElevenThreeFiveFixed20Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars20_4 : List ℕ := [7, 11, 13, 14, 15, 52, 56, 84, 88, 100, 104, 112, 116, 120, 127, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 148, 152, 164, 168, 176, 180, 184, 191, 196, 200, 208, 212, 216, 223, 224, 228, 232, 239, 240, 244, 247, 248, 251, 253, 254, 255]
private def triFixedRows20_4 : List TriRow := [
  ⟨7,84,false,19⟩,
  ⟨11,56,false,22⟩,
  ⟨13,240,true,9⟩,
  ⟨14,196,false,6⟩,
  ⟨14,244,true,8⟩,
  ⟨15,112,true,9⟩,
  ⟨52,88,false,23⟩,
  ⟨100,120,false,13⟩,
  ⟨104,116,false,13⟩,
  ⟨112,135,true,9⟩,
  ⟨116,120,false,6⟩,
  ⟨131,208,false,23⟩,
  ⟨133,208,false,23⟩,
  ⟨134,208,false,23⟩,
  ⟨135,196,false,7⟩,
  ⟨137,208,false,23⟩,
  ⟨138,208,false,23⟩,
  ⟨139,168,false,7⟩,
  ⟨139,240,true,9⟩,
  ⟨140,208,false,23⟩,
  ⟨141,164,false,19⟩,
  ⟨142,152,false,18⟩,
  ⟨148,168,false,16⟩,
  ⟨148,216,false,7⟩,
  ⟨176,143,true,9⟩,
  ⟨180,184,false,19⟩,
  ⟨196,216,false,9⟩,
  ⟨200,212,false,19⟩,
  ⟨208,143,true,9⟩,
  ⟨228,232,false,12⟩,
  ⟨232,143,true,8⟩,
  ⟨143,244,true,23⟩
]
def triFixedProof20_4 : TriFixedProof triFixedMasks20 [(208,true), (224,false)] :=
  .leaf triFixedVars20_4 triFixedRows20_4 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow20, a∈triFixedVars20_4) _ (triFixedLowCover20 _ h hx))
#print axioms triFixedProof20_4
end UnionClosedBoundary.FiniteMask
