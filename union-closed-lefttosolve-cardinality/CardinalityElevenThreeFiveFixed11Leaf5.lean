import CardinalityElevenThreeFiveFixed11Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars11_5 : List ℕ := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 38, 56, 63, 70, 88, 95, 98, 100, 102, 104, 111, 112, 119, 120, 123, 125, 126, 127, 134, 152, 159, 162, 164, 166, 168, 175, 176, 183, 184, 187, 189, 190, 191, 194, 196, 198, 200, 207, 208, 215, 216, 222, 223, 224, 226, 228, 230, 232, 238, 239, 240, 243, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
private def triFixedRows11_5 : List TriRow := [
  ⟨7,102,false,9⟩,
  ⟨7,166,false,5⟩,
  ⟨7,198,false,8⟩,
  ⟨11,38,false,15⟩,
  ⟨11,162,false,7⟩,
  ⟨13,88,false,19⟩,
  ⟨13,104,false,3⟩,
  ⟨14,98,false,3⟩,
  ⟨14,104,false,17⟩,
  ⟨14,166,false,2⟩,
  ⟨14,230,true,1⟩,
  ⟨15,38,false,7⟩,
  ⟨15,104,true,1⟩,
  ⟨15,166,true,1⟩,
  ⟨15,198,true,1⟩,
  ⟨15,230,true,9⟩,
  ⟨19,56,false,5⟩,
  ⟨19,112,false,8⟩,
  ⟨19,162,false,8⟩,
  ⟨19,166,true,1⟩,
  ⟨19,224,true,1⟩,
  ⟨21,176,false,22⟩,
  ⟨21,224,true,1⟩,
  ⟨22,152,false,23⟩,
  ⟨23,98,true,1⟩,
  ⟨23,134,false,8⟩,
  ⟨23,198,true,1⟩,
  ⟨23,230,true,9⟩,
  ⟨25,162,true,1⟩,
  ⟨25,164,true,1⟩,
  ⟨25,176,false,1⟩,
  ⟨25,216,false,19⟩,
  ⟨25,224,true,1⟩,
  ⟨26,102,true,1⟩,
  ⟨26,134,false,3⟩,
  ⟨26,184,false,19⟩,
  ⟨27,56,false,9⟩,
  ⟨27,104,true,1⟩,
  ⟨27,224,true,9⟩,
  ⟨28,134,false,10⟩,
  ⟨28,164,false,12⟩,
  ⟨28,166,true,1⟩,
  ⟨29,56,false,9⟩,
  ⟨29,104,true,1⟩,
  ⟨29,224,true,9⟩,
  ⟨30,70,false,19⟩,
  ⟨38,31,true,1⟩,
  ⟨70,88,false,3⟩,
  ⟨70,31,true,1⟩,
  ⟨88,134,true,1⟩,
  ⟨98,120,false,19⟩,
  ⟨100,168,false,23⟩,
  ⟨102,31,true,9⟩,
  ⟨112,164,false,10⟩,
  ⟨112,226,false,4⟩,
  ⟨112,230,true,1⟩,
  ⟨134,31,true,1⟩,
  ⟨162,240,false,6⟩,
  ⟨166,31,true,9⟩,
  ⟨198,31,true,9⟩,
  ⟨226,232,false,1⟩,
  ⟨226,240,false,12⟩,
  ⟨226,248,true,1⟩,
  ⟨228,232,false,18⟩,
  ⟨228,248,true,1⟩,
  ⟨31,230,true,23⟩,
  ⟨230,248,true,9⟩
]
def triFixedProof11_5 : TriFixedProof triFixedMasks11 [(194,false), (196,false), (200,false), (208,false)] :=
  .leaf triFixedVars11_5 triFixedRows11_5 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow11, a∈triFixedVars11_5) _ (triFixedLowCover11 _ h hx))
#print axioms triFixedProof11_5
end UnionClosedBoundary.FiniteMask
