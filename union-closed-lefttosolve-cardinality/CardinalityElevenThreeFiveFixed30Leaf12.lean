import CardinalityElevenThreeFiveFixed30Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars30_12 : List ℕ := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 336, 352, 368, 385, 386, 387, 388, 392, 396, 400, 416, 432, 448, 449, 450, 451, 452, 456, 460, 464, 480, 496]
private def triFixedRows30_12 : List TriRow := [
  ⟨67,352,false,23⟩,
  ⟨76,352,false,23⟩,
  ⟨112,321,false,21⟩,
  ⟨131,176,false,18⟩,
  ⟨140,224,false,12⟩,
  ⟨193,352,false,23⟩,
  ⟨194,352,false,23⟩,
  ⟨195,208,false,17⟩,
  ⟨196,352,false,23⟩,
  ⟨200,352,false,23⟩,
  ⟨259,352,false,23⟩,
  ⟨268,352,false,23⟩,
  ⟨304,322,false,21⟩,
  ⟨323,352,false,19⟩,
  ⟨324,464,false,16⟩,
  ⟨328,368,false,19⟩,
  ⟨332,352,false,19⟩,
  ⟨352,385,false,23⟩,
  ⟨352,449,false,19⟩,
  ⟨352,450,false,19⟩,
  ⟨352,452,false,19⟩,
  ⟨352,456,false,19⟩
]
def triFixedProof30_12 : TriFixedProof triFixedMasks30 [(352,true), (386,false), (388,false), (392,false), (400,false), (416,false)] :=
  .leaf triFixedVars30_12 triFixedRows30_12 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow30, a∈triFixedVars30_12) _ (triFixedLowCover30 _ h hx))
#print axioms triFixedProof30_12
end UnionClosedBoundary.FiniteMask
