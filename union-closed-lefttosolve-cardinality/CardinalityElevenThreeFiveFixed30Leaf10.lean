import CardinalityElevenThreeFiveFixed30Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars30_10 : List ℕ := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 336, 352, 368, 385, 386, 387, 388, 392, 396, 400, 416, 432, 448, 449, 450, 451, 452, 456, 460, 464, 480, 496]
private def triFixedRows30_10 : List TriRow := [
  ⟨67,328,false,23⟩,
  ⟨112,328,false,23⟩,
  ⟨140,176,false,18⟩,
  ⟨193,328,false,23⟩,
  ⟨194,328,false,23⟩,
  ⟨200,240,false,17⟩,
  ⟨208,328,false,23⟩,
  ⟨224,328,false,23⟩,
  ⟨259,328,false,23⟩,
  ⟨268,321,false,23⟩,
  ⟨304,328,false,23⟩,
  ⟨322,332,false,19⟩,
  ⟨323,328,false,19⟩,
  ⟨328,368,false,19⟩,
  ⟨328,385,false,23⟩,
  ⟨328,449,false,19⟩,
  ⟨328,450,false,19⟩,
  ⟨328,464,false,19⟩,
  ⟨328,480,false,19⟩
]
def triFixedProof30_10 : TriFixedProof triFixedMasks30 [(328,true), (336,false), (352,false), (386,false), (388,false), (392,false), (400,false), (416,false)] :=
  .leaf triFixedVars30_10 triFixedRows30_10 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow30, a∈triFixedVars30_10) _ (triFixedLowCover30 _ h hx))
#print axioms triFixedProof30_10
end UnionClosedBoundary.FiniteMask
