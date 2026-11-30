import CardinalityElevenThreeFiveFixed11Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars11_8 : List ℕ := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 38, 56, 70, 88, 98, 100, 102, 104, 112, 120, 134, 152, 162, 164, 166, 168, 176, 184, 194, 196, 198, 200, 208, 216, 223, 224, 226, 228, 230, 232, 240, 247, 248, 253, 254, 255]
private def triFixedRows11_8 : List TriRow := [
  ⟨7,166,false,11⟩,
  ⟨11,200,false,23⟩,
  ⟨13,200,false,23⟩,
  ⟨14,200,false,23⟩,
  ⟨15,38,false,17⟩,
  ⟨19,176,false,21⟩,
  ⟨21,152,false,22⟩,
  ⟨22,112,false,14⟩,
  ⟨23,224,true,9⟩,
  ⟨25,200,false,23⟩,
  ⟨26,200,false,23⟩,
  ⟨27,88,false,12⟩,
  ⟨28,200,false,23⟩,
  ⟨29,224,true,9⟩,
  ⟨30,56,false,14⟩,
  ⟨70,200,false,23⟩,
  ⟨98,200,false,23⟩,
  ⟨100,200,false,23⟩,
  ⟨102,104,false,19⟩,
  ⟨134,200,false,23⟩,
  ⟨162,200,false,23⟩,
  ⟨164,200,false,23⟩,
  ⟨168,194,false,14⟩,
  ⟨196,240,false,18⟩,
  ⟨198,200,false,19⟩,
  ⟨200,226,false,19⟩,
  ⟨200,228,false,19⟩,
  ⟨200,31,true,9⟩,
  ⟨31,230,true,23⟩,
  ⟨230,248,true,9⟩
]
def triFixedProof11_8 : TriFixedProof triFixedMasks11 [(200,true), (208,false)] :=
  .leaf triFixedVars11_8 triFixedRows11_8 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow11, a∈triFixedVars11_8) _ (triFixedLowCover11 _ h hx))
#print axioms triFixedProof11_8
end UnionClosedBoundary.FiniteMask
