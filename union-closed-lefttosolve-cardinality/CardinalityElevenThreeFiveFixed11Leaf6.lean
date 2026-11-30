import CardinalityElevenThreeFiveFixed11Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars11_6 : List ℕ := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 38, 56, 70, 88, 98, 100, 102, 104, 112, 120, 134, 152, 162, 164, 166, 168, 176, 184, 194, 196, 198, 200, 208, 216, 223, 224, 226, 228, 230, 232, 240, 248, 253, 254, 255]
private def triFixedRows11_6 : List TriRow := [
  ⟨7,194,false,23⟩,
  ⟨11,194,false,23⟩,
  ⟨13,134,false,14⟩,
  ⟨14,194,false,23⟩,
  ⟨19,194,false,23⟩,
  ⟨21,100,false,17⟩,
  ⟨22,194,false,23⟩,
  ⟨25,120,false,18⟩,
  ⟨26,194,false,23⟩,
  ⟨28,164,false,20⟩,
  ⟨29,224,true,9⟩,
  ⟨30,70,false,19⟩,
  ⟨38,56,false,13⟩,
  ⟨56,98,false,10⟩,
  ⟨88,194,false,23⟩,
  ⟨104,194,false,23⟩,
  ⟨112,194,false,23⟩,
  ⟨152,194,false,23⟩,
  ⟨162,184,false,19⟩,
  ⟨168,194,false,23⟩,
  ⟨176,194,false,23⟩,
  ⟨194,216,false,19⟩,
  ⟨194,232,false,19⟩,
  ⟨194,240,false,19⟩,
  ⟨194,31,true,9⟩,
  ⟨31,248,true,23⟩,
  ⟨230,248,true,9⟩
]
def triFixedProof11_6 : TriFixedProof triFixedMasks11 [(194,true), (196,false), (200,false), (208,false)] :=
  .leaf triFixedVars11_6 triFixedRows11_6 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow11, a∈triFixedVars11_6) _ (triFixedLowCover11 _ h hx))
#print axioms triFixedProof11_6
end UnionClosedBoundary.FiniteMask
