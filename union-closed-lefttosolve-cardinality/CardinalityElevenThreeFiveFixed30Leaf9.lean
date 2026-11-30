import CardinalityElevenThreeFiveFixed30Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars30_9 : List ℕ := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 336, 352, 368, 380, 385, 386, 387, 388, 392, 396, 399, 400, 416, 432, 435, 444, 448, 449, 450, 451, 452, 456, 459, 460, 461, 462, 463, 464, 480, 496, 498, 499, 500, 508]
private def triFixedRows30_9 : List TriRow := [
  ⟨67,208,false,21⟩,
  ⟨67,224,false,2⟩,
  ⟨76,112,false,23⟩,
  ⟨131,140,false,12⟩,
  ⟨131,176,false,12⟩,
  ⟨140,176,false,12⟩,
  ⟨193,204,false,19⟩,
  ⟨193,240,false,3⟩,
  ⟨194,240,false,5⟩,
  ⟨194,456,false,18⟩,
  ⟨195,200,false,13⟩,
  ⟨195,224,false,6⟩,
  ⟨196,240,false,2⟩,
  ⟨196,464,false,2⟩,
  ⟨196,480,false,19⟩,
  ⟨200,240,false,9⟩,
  ⟨224,449,false,6⟩,
  ⟨224,452,false,6⟩,
  ⟨259,268,false,3⟩,
  ⟨259,304,false,20⟩,
  ⟨268,304,false,3⟩,
  ⟨268,322,false,17⟩,
  ⟨321,332,false,17⟩,
  ⟨321,368,false,6⟩,
  ⟨322,368,false,6⟩,
  ⟨323,324,false,17⟩,
  ⟨324,368,false,5⟩,
  ⟨332,368,true,1⟩,
  ⟨385,396,false,17⟩,
  ⟨385,432,false,6⟩,
  ⟨387,396,true,1⟩,
  ⟨387,432,true,1⟩,
  ⟨387,456,true,1⟩,
  ⟨396,432,true,1⟩,
  ⟨432,450,true,1⟩,
  ⟨432,452,true,1⟩,
  ⟨449,452,false,12⟩,
  ⟨449,460,true,1⟩,
  ⟨450,464,false,17⟩,
  ⟨450,460,true,1⟩,
  ⟨451,460,true,9⟩,
  ⟨451,496,true,9⟩,
  ⟨460,496,true,9⟩
]
def triFixedProof30_9 : TriFixedProof triFixedMasks30 [(328,false), (336,false), (352,false), (386,false), (388,false), (392,false), (400,false), (416,false)] :=
  .leaf triFixedVars30_9 triFixedRows30_9 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow30, a∈triFixedVars30_9) _ (triFixedLowCover30 _ h hx))
#print axioms triFixedProof30_9
end UnionClosedBoundary.FiniteMask
