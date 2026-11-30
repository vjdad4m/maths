import CardinalityElevenThreeFiveFixed11Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars11_9 : List ℕ := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 38, 56, 70, 88, 98, 100, 102, 104, 112, 120, 134, 152, 162, 164, 166, 168, 176, 184, 191, 194, 196, 198, 200, 208, 216, 223, 224, 226, 228, 230, 232, 239, 240, 248, 251, 253, 254, 255]
private def triFixedRows11_9 : List TriRow := [
  ⟨11,104,false,9⟩,
  ⟨11,248,true,9⟩,
  ⟨13,88,false,19⟩,
  ⟨14,200,false,22⟩,
  ⟨15,224,true,9⟩,
  ⟨19,208,false,23⟩,
  ⟨21,208,false,23⟩,
  ⟨22,208,false,23⟩,
  ⟨23,38,false,16⟩,
  ⟨25,208,false,23⟩,
  ⟨26,208,false,23⟩,
  ⟨27,152,false,14⟩,
  ⟨28,208,false,23⟩,
  ⟨29,56,false,10⟩,
  ⟨29,224,true,9⟩,
  ⟨30,56,false,9⟩,
  ⟨70,208,false,23⟩,
  ⟨98,208,false,23⟩,
  ⟨100,208,false,23⟩,
  ⟨102,104,false,11⟩,
  ⟨112,196,false,9⟩,
  ⟨134,208,false,23⟩,
  ⟨162,208,false,23⟩,
  ⟨164,208,false,23⟩,
  ⟨166,176,false,19⟩,
  ⟨168,196,false,13⟩,
  ⟨168,31,true,9⟩,
  ⟨194,216,false,18⟩,
  ⟨198,208,false,19⟩,
  ⟨208,226,false,19⟩,
  ⟨208,228,false,19⟩,
  ⟨208,31,true,9⟩,
  ⟨31,230,true,23⟩,
  ⟨230,248,true,9⟩
]
def triFixedProof11_9 : TriFixedProof triFixedMasks11 [(208,true)] :=
  .leaf triFixedVars11_9 triFixedRows11_9 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow11, a∈triFixedVars11_9) _ (triFixedLowCover11 _ h hx))
#print axioms triFixedProof11_9
end UnionClosedBoundary.FiniteMask
