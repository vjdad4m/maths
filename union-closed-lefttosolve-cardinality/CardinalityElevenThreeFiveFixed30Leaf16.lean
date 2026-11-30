import CardinalityElevenThreeFiveFixed30Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars30_16 : List ℕ := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 336, 352, 368, 385, 386, 387, 388, 392, 396, 400, 416, 432, 448, 449, 450, 451, 452, 456, 460, 464, 480, 496]
private def triFixedRows30_16 : List TriRow := [
  ⟨76,112,false,23⟩,
  ⟨131,400,false,23⟩,
  ⟨140,400,false,23⟩,
  ⟨176,385,false,22⟩,
  ⟨193,400,false,23⟩,
  ⟨194,400,false,23⟩,
  ⟨196,400,false,23⟩,
  ⟨200,400,false,23⟩,
  ⟨259,400,false,23⟩,
  ⟨268,400,false,23⟩,
  ⟨304,386,false,20⟩,
  ⟨321,400,false,23⟩,
  ⟨322,400,false,23⟩,
  ⟨323,352,false,19⟩,
  ⟨324,400,false,23⟩,
  ⟨328,400,false,23⟩,
  ⟨332,336,false,18⟩,
  ⟨387,400,false,19⟩,
  ⟨388,432,false,19⟩,
  ⟨392,464,false,19⟩,
  ⟨396,400,false,19⟩,
  ⟨400,449,false,19⟩,
  ⟨400,450,false,19⟩,
  ⟨400,452,false,19⟩,
  ⟨400,456,false,19⟩
]
def triFixedProof30_16 : TriFixedProof triFixedMasks30 [(400,true), (416,false)] :=
  .leaf triFixedVars30_16 triFixedRows30_16 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow30, a∈triFixedVars30_16) _ (triFixedLowCover30 _ h hx))
#print axioms triFixedProof30_16
end UnionClosedBoundary.FiniteMask
