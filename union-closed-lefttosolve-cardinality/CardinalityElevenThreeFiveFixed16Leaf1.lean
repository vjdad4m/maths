import CardinalityElevenThreeFiveFixed16Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars16_1 : List ℕ := [7, 19, 21, 22, 23, 104, 112, 168, 176, 200, 208, 224, 232, 240, 259, 261, 262, 263, 273, 274, 275, 276, 277, 278, 279, 296, 304, 328, 336, 352, 360, 368, 375, 383, 392, 400, 416, 424, 432, 439, 447, 448, 456, 464, 471, 479, 480, 488, 495, 496, 503, 505, 506, 507, 509, 510, 511]
private def triFixedRows16_1 : List TriRow := [
  ⟨7,488,true,22⟩,
  ⟨19,488,true,13⟩,
  ⟨21,488,true,23⟩,
  ⟨22,176,false,10⟩,
  ⟨104,176,false,12⟩,
  ⟨112,168,false,21⟩,
  ⟨200,279,true,23⟩,
  ⟨208,328,false,22⟩,
  ⟨232,240,false,19⟩,
  ⟨259,448,false,13⟩,
  ⟨262,304,false,19⟩,
  ⟨273,352,false,12⟩,
  ⟨273,488,true,9⟩,
  ⟨274,488,true,9⟩,
  ⟨275,488,true,10⟩,
  ⟨276,416,false,16⟩,
  ⟨277,400,false,18⟩,
  ⟨278,488,true,19⟩,
  ⟨296,368,false,19⟩,
  ⟨336,392,false,14⟩,
  ⟨352,279,true,9⟩,
  ⟨360,279,true,19⟩,
  ⟨424,279,true,19⟩,
  ⟨432,279,true,9⟩,
  ⟨448,279,true,9⟩,
  ⟨456,464,false,19⟩,
  ⟨279,488,true,61⟩,
  ⟨279,496,true,23⟩
]
def triFixedProof16_1 : TriFixedProof triFixedMasks16 [] :=
  .leaf triFixedVars16_1 triFixedRows16_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow16, a∈triFixedVars16_1) _ (triFixedLowCover16 _ h hx))
#print axioms triFixedProof16_1
end UnionClosedBoundary.FiniteMask
