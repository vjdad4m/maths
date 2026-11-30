import CardinalityElevenThreeFiveFixed20Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars20_3 : List ℕ := [7, 11, 13, 14, 15, 52, 56, 63, 84, 88, 95, 100, 104, 111, 112, 116, 120, 126, 127, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 148, 152, 159, 164, 168, 175, 176, 180, 183, 184, 189, 190, 191, 196, 200, 207, 208, 212, 216, 219, 221, 222, 223, 224, 228, 231, 232, 235, 238, 239, 240, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
private def triFixedRows20_3 : List TriRow := [
  ⟨7,164,false,13⟩,
  ⟨7,240,true,6⟩,
  ⟨7,244,true,3⟩,
  ⟨11,56,false,4⟩,
  ⟨11,104,false,7⟩,
  ⟨11,240,true,9⟩,
  ⟨13,52,false,21⟩,
  ⟨14,104,false,16⟩,
  ⟨14,112,true,1⟩,
  ⟨14,180,true,1⟩,
  ⟨14,216,true,1⟩,
  ⟨14,240,true,4⟩,
  ⟨15,52,true,1⟩,
  ⟨15,88,true,1⟩,
  ⟨15,100,true,1⟩,
  ⟨15,112,true,9⟩,
  ⟨15,148,true,1⟩,
  ⟨15,200,true,1⟩,
  ⟨15,216,true,5⟩,
  ⟨52,141,true,1⟩,
  ⟨56,116,false,19⟩,
  ⟨84,133,false,19⟩,
  ⟨84,143,true,4⟩,
  ⟨88,140,false,20⟩,
  ⟨88,212,false,2⟩,
  ⟨100,120,false,19⟩,
  ⟨100,131,true,1⟩,
  ⟨100,133,false,2⟩,
  ⟨112,131,true,1⟩,
  ⟨112,133,true,1⟩,
  ⟨112,134,true,1⟩,
  ⟨112,137,true,1⟩,
  ⟨112,138,true,1⟩,
  ⟨131,148,false,1⟩,
  ⟨131,152,false,6⟩,
  ⟨131,168,false,12⟩,
  ⟨131,216,true,1⟩,
  ⟨131,232,true,1⟩,
  ⟨133,216,true,1⟩,
  ⟨134,176,false,10⟩,
  ⟨134,180,false,9⟩,
  ⟨134,248,true,3⟩,
  ⟨135,176,true,1⟩,
  ⟨135,196,false,18⟩,
  ⟨137,176,false,11⟩,
  ⟨137,216,false,11⟩,
  ⟨138,184,false,19⟩,
  ⟨138,232,false,1⟩,
  ⟨138,244,true,2⟩,
  ⟨139,168,false,10⟩,
  ⟨139,200,false,8⟩,
  ⟨140,228,false,4⟩,
  ⟨141,148,false,8⟩,
  ⟨141,244,true,9⟩,
  ⟨142,148,false,13⟩,
  ⟨142,196,false,5⟩,
  ⟨142,228,true,1⟩,
  ⟨152,212,false,18⟩,
  ⟨164,232,false,8⟩,
  ⟨164,143,true,1⟩,
  ⟨180,143,true,9⟩,
  ⟨200,228,false,14⟩,
  ⟨232,143,true,9⟩,
  ⟨143,244,true,23⟩,
  ⟨244,248,true,1⟩
]
def triFixedProof20_3 : TriFixedProof triFixedMasks20 [(208,false), (224,false)] :=
  .leaf triFixedVars20_3 triFixedRows20_3 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow20, a∈triFixedVars20_3) _ (triFixedLowCover20 _ h hx))
#print axioms triFixedProof20_3
end UnionClosedBoundary.FiniteMask
