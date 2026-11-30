import CardinalityElevenThreeFiveFixed25Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars25_1 : List ℕ := [7, 104, 112, 131, 133, 134, 135, 168, 176, 200, 208, 224, 232, 239, 240, 247, 259, 261, 262, 263, 296, 304, 328, 336, 352, 360, 367, 368, 375, 385, 386, 387, 388, 389, 390, 391, 392, 400, 407, 416, 423, 424, 430, 431, 432, 439, 448, 456, 461, 462, 463, 464, 469, 470, 471, 480, 487, 488, 491, 493, 494, 495, 496, 499, 501, 502, 503, 504]
private def triFixedRows25_1 : List TriRow := [
  ⟨7,360,true,5⟩,
  ⟨7,368,true,9⟩,
  ⟨104,336,false,8⟩,
  ⟨104,368,false,10⟩,
  ⟨112,135,true,9⟩,
  ⟨112,232,false,2⟩,
  ⟨112,360,false,9⟩,
  ⟨131,400,false,19⟩,
  ⟨133,168,false,6⟩,
  ⟨133,416,false,5⟩,
  ⟨133,488,true,9⟩,
  ⟨134,224,false,9⟩,
  ⟨134,416,false,3⟩,
  ⟨134,496,true,9⟩,
  ⟨135,232,true,9⟩,
  ⟨168,432,false,16⟩,
  ⟨176,263,true,9⟩,
  ⟨176,296,false,13⟩,
  ⟨200,240,false,19⟩,
  ⟨200,263,true,2⟩,
  ⟨208,232,false,7⟩,
  ⟨208,328,false,15⟩,
  ⟨224,388,false,12⟩,
  ⟨259,296,false,9⟩,
  ⟨259,416,false,12⟩,
  ⟨261,448,false,22⟩,
  ⟨262,352,false,10⟩,
  ⟨262,416,false,2⟩,
  ⟨262,488,true,9⟩,
  ⟨263,360,true,4⟩,
  ⟨304,385,false,19⟩,
  ⟨304,392,false,3⟩,
  ⟨328,391,true,7⟩,
  ⟨336,456,false,3⟩,
  ⟨336,391,true,9⟩,
  ⟨352,391,true,9⟩,
  ⟨385,480,false,2⟩,
  ⟨386,464,false,4⟩,
  ⟨386,480,false,17⟩,
  ⟨387,488,true,8⟩,
  ⟨387,496,true,9⟩,
  ⟨388,424,false,9⟩,
  ⟨389,392,false,7⟩,
  ⟨389,456,true,1⟩,
  ⟨389,464,true,1⟩,
  ⟨389,496,true,9⟩,
  ⟨390,392,false,12⟩,
  ⟨390,400,false,3⟩,
  ⟨390,424,true,1⟩,
  ⟨390,456,true,1⟩,
  ⟨390,464,true,1⟩,
  ⟨400,391,true,1⟩,
  ⟨416,391,true,1⟩,
  ⟨424,391,true,9⟩,
  ⟨456,464,false,13⟩,
  ⟨391,488,true,23⟩,
  ⟨391,496,true,23⟩,
  ⟨488,496,true,1⟩
]
def triFixedProof25_1 : TriFixedProof triFixedMasks25 [] :=
  .leaf triFixedVars25_1 triFixedRows25_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow25, a∈triFixedVars25_1) _ (triFixedLowCover25 _ h hx))
#print axioms triFixedProof25_1
end UnionClosedBoundary.FiniteMask
