import CardinalityElevenThreeFiveFixed20Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars20_5 : List ℕ := [7, 11, 13, 14, 15, 52, 56, 84, 88, 100, 104, 112, 116, 120, 127, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 148, 152, 164, 168, 176, 180, 184, 191, 196, 200, 208, 212, 216, 223, 224, 228, 232, 239, 240, 244, 247, 248, 251, 253, 254, 255]
private def triFixedRows20_5 : List TriRow := [
  ⟨7,52,false,14⟩,
  ⟨7,84,false,8⟩,
  ⟨11,56,false,19⟩,
  ⟨13,52,false,5⟩,
  ⟨13,200,false,7⟩,
  ⟨13,240,true,9⟩,
  ⟨14,164,false,20⟩,
  ⟨15,112,true,9⟩,
  ⟨15,208,true,7⟩,
  ⟨56,100,false,4⟩,
  ⟨84,200,false,15⟩,
  ⟨88,212,false,19⟩,
  ⟨100,120,false,19⟩,
  ⟨104,116,false,19⟩,
  ⟨112,135,true,9⟩,
  ⟨131,224,false,23⟩,
  ⟨133,224,false,23⟩,
  ⟨134,224,false,23⟩,
  ⟨135,196,false,4⟩,
  ⟨137,224,false,23⟩,
  ⟨138,224,false,23⟩,
  ⟨139,152,false,7⟩,
  ⟨139,248,true,7⟩,
  ⟨140,224,false,23⟩,
  ⟨141,148,false,5⟩,
  ⟨141,152,false,6⟩,
  ⟨141,168,false,6⟩,
  ⟨142,152,false,9⟩,
  ⟨142,240,true,9⟩,
  ⟨148,168,false,17⟩,
  ⟨176,143,true,9⟩,
  ⟨180,184,false,19⟩,
  ⟨196,216,false,19⟩,
  ⟨224,143,true,9⟩,
  ⟨228,232,false,19⟩,
  ⟨143,244,true,23⟩
]
def triFixedProof20_5 : TriFixedProof triFixedMasks20 [(224,true)] :=
  .leaf triFixedVars20_5 triFixedRows20_5 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow20, a∈triFixedVars20_5) _ (triFixedLowCover20 _ h hx))
#print axioms triFixedProof20_5
end UnionClosedBoundary.FiniteMask
