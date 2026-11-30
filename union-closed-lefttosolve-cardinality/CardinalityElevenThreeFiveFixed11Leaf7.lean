import CardinalityElevenThreeFiveFixed11Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars11_7 : List ℕ := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 38, 56, 70, 88, 98, 100, 102, 104, 112, 120, 134, 152, 162, 164, 166, 168, 176, 184, 191, 194, 196, 198, 200, 208, 216, 223, 224, 226, 228, 230, 232, 240, 248, 251, 253, 254, 255]
private def triFixedRows11_7 : List TriRow := [
  ⟨7,196,false,23⟩,
  ⟨11,98,false,14⟩,
  ⟨13,196,false,23⟩,
  ⟨14,196,false,23⟩,
  ⟨15,70,false,17⟩,
  ⟨21,196,false,23⟩,
  ⟨22,196,false,23⟩,
  ⟨23,134,false,17⟩,
  ⟨25,226,true,9⟩,
  ⟨26,194,false,15⟩,
  ⟨27,166,true,9⟩,
  ⟨28,196,false,23⟩,
  ⟨29,56,false,9⟩,
  ⟨29,228,true,9⟩,
  ⟨30,38,false,18⟩,
  ⟨56,164,false,9⟩,
  ⟨88,196,false,23⟩,
  ⟨100,120,false,14⟩,
  ⟨104,196,false,23⟩,
  ⟨112,196,false,23⟩,
  ⟨152,196,false,23⟩,
  ⟨162,184,false,18⟩,
  ⟨168,196,false,23⟩,
  ⟨176,196,false,23⟩,
  ⟨196,216,false,19⟩,
  ⟨196,232,false,19⟩,
  ⟨196,240,false,19⟩,
  ⟨196,31,true,9⟩,
  ⟨31,248,true,23⟩,
  ⟨230,248,true,9⟩
]
def triFixedProof11_7 : TriFixedProof triFixedMasks11 [(196,true), (200,false), (208,false)] :=
  .leaf triFixedVars11_7 triFixedRows11_7 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow11, a∈triFixedVars11_7) _ (triFixedLowCover11 _ h hx))
#print axioms triFixedProof11_7
end UnionClosedBoundary.FiniteMask
