import CardinalityElevenThreeFiveFixed30Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars30_11 : List ℕ := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 336, 352, 368, 385, 386, 387, 388, 392, 396, 400, 416, 432, 448, 449, 450, 451, 452, 456, 460, 464, 480, 496]
private def triFixedRows30_11 : List TriRow := [
  ⟨67,336,false,23⟩,
  ⟨76,336,false,23⟩,
  ⟨131,176,false,18⟩,
  ⟨193,336,false,23⟩,
  ⟨194,336,false,23⟩,
  ⟨196,336,false,23⟩,
  ⟨200,336,false,23⟩,
  ⟨204,208,false,18⟩,
  ⟨259,336,false,23⟩,
  ⟨268,336,false,23⟩,
  ⟨304,321,false,18⟩,
  ⟨322,368,false,19⟩,
  ⟨323,336,false,19⟩,
  ⟨324,480,false,17⟩,
  ⟨328,464,false,14⟩,
  ⟨332,336,false,19⟩,
  ⟨336,385,false,23⟩,
  ⟨336,449,false,19⟩,
  ⟨336,450,false,19⟩,
  ⟨336,452,false,19⟩,
  ⟨336,456,false,19⟩
]
def triFixedProof30_11 : TriFixedProof triFixedMasks30 [(336,true), (352,false), (386,false), (388,false), (392,false), (400,false), (416,false)] :=
  .leaf triFixedVars30_11 triFixedRows30_11 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow30, a∈triFixedVars30_11) _ (triFixedLowCover30 _ h hx))
#print axioms triFixedProof30_11
end UnionClosedBoundary.FiniteMask
