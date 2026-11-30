import CardinalityElevenThreeFiveFixed26Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars26_5 : List ℕ := [35, 76, 112, 131, 140, 161, 162, 163, 176, 196, 200, 204, 208, 224, 239, 240, 259, 268, 289, 290, 291, 304, 324, 328, 332, 336, 352, 367, 368, 385, 386, 387, 388, 392, 396, 400, 416, 417, 418, 419, 431, 432, 448, 452, 456, 460, 464, 480, 487, 491, 495, 496, 499, 508]
private def triFixedRows26_5 : List TriRow := [
  ⟨35,112,false,7⟩,
  ⟨35,204,true,9⟩,
  ⟨76,112,false,12⟩,
  ⟨76,291,true,9⟩,
  ⟨131,448,false,23⟩,
  ⟨140,416,false,17⟩,
  ⟨161,448,false,23⟩,
  ⟨162,448,false,23⟩,
  ⟨163,176,false,18⟩,
  ⟨196,416,false,6⟩,
  ⟨196,419,true,9⟩,
  ⟨200,240,false,17⟩,
  ⟨200,419,true,6⟩,
  ⟨208,388,false,17⟩,
  ⟨224,456,false,19⟩,
  ⟨259,448,false,23⟩,
  ⟨268,352,false,13⟩,
  ⟨268,419,true,9⟩,
  ⟨289,448,false,23⟩,
  ⟨290,448,false,23⟩,
  ⟨291,304,false,6⟩,
  ⟨304,324,false,12⟩,
  ⟨324,368,false,10⟩,
  ⟨328,368,false,8⟩,
  ⟨328,385,false,10⟩,
  ⟨332,336,false,9⟩,
  ⟨332,352,false,10⟩,
  ⟨336,392,false,14⟩,
  ⟨385,480,false,6⟩,
  ⟨386,432,false,9⟩,
  ⟨386,464,false,12⟩,
  ⟨387,448,false,19⟩,
  ⟨392,432,false,8⟩,
  ⟨396,400,false,19⟩,
  ⟨417,448,false,19⟩,
  ⟨418,448,false,19⟩,
  ⟨452,464,false,7⟩,
  ⟨452,480,false,11⟩,
  ⟨419,460,true,23⟩,
  ⟨419,496,true,9⟩,
  ⟨460,496,true,9⟩
]
def triFixedProof26_5 : TriFixedProof triFixedMasks26 [(448,true)] :=
  .leaf triFixedVars26_5 triFixedRows26_5 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow26, a∈triFixedVars26_5) _ (triFixedLowCover26 _ h hx))
#print axioms triFixedProof26_5
end UnionClosedBoundary.FiniteMask
