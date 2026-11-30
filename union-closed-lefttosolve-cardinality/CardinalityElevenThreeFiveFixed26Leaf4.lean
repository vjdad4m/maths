import CardinalityElevenThreeFiveFixed26Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars26_4 : List ℕ := [35, 76, 112, 131, 140, 161, 162, 163, 176, 196, 200, 204, 208, 224, 239, 240, 259, 268, 289, 290, 291, 304, 324, 328, 332, 336, 352, 367, 368, 385, 386, 387, 388, 392, 396, 400, 416, 417, 418, 419, 432, 448, 452, 456, 460, 463, 464, 480, 493, 494, 495, 496, 499, 508]
private def triFixedRows26_4 : List TriRow := [
  ⟨35,304,false,22⟩,
  ⟨76,112,false,13⟩,
  ⟨76,291,true,9⟩,
  ⟨112,161,false,9⟩,
  ⟨131,388,false,11⟩,
  ⟨140,416,false,23⟩,
  ⟨161,460,true,8⟩,
  ⟨162,240,false,13⟩,
  ⟨162,460,true,9⟩,
  ⟨163,204,true,9⟩,
  ⟨176,418,false,18⟩,
  ⟨196,416,false,23⟩,
  ⟨200,416,false,23⟩,
  ⟨208,386,false,7⟩,
  ⟨224,417,false,19⟩,
  ⟨259,400,false,22⟩,
  ⟨268,416,false,23⟩,
  ⟨289,368,false,15⟩,
  ⟨290,480,false,19⟩,
  ⟨291,352,false,8⟩,
  ⟨324,416,false,23⟩,
  ⟨328,416,false,23⟩,
  ⟨332,336,false,15⟩,
  ⟨352,386,false,14⟩,
  ⟨385,432,false,17⟩,
  ⟨387,388,false,10⟩,
  ⟨387,460,true,9⟩,
  ⟨392,464,false,18⟩,
  ⟨396,416,false,19⟩,
  ⟨416,452,false,19⟩,
  ⟨416,456,false,19⟩,
  ⟨419,460,true,23⟩,
  ⟨419,496,true,9⟩,
  ⟨460,496,true,9⟩
]
def triFixedProof26_4 : TriFixedProof triFixedMasks26 [(416,true), (448,false)] :=
  .leaf triFixedVars26_4 triFixedRows26_4 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow26, a∈triFixedVars26_4) _ (triFixedLowCover26 _ h hx))
#print axioms triFixedProof26_4
end UnionClosedBoundary.FiniteMask
