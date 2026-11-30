import CardinalityElevenThreeFiveFixed30Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars30_15 : List ℕ := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 336, 352, 368, 385, 386, 387, 388, 392, 396, 400, 416, 432, 448, 449, 450, 451, 452, 456, 460, 464, 480, 496]
private def triFixedRows30_15 : List TriRow := [
  ⟨67,76,false,16⟩,
  ⟨131,392,false,23⟩,
  ⟨176,392,false,23⟩,
  ⟨193,392,false,23⟩,
  ⟨194,392,false,23⟩,
  ⟨195,196,false,18⟩,
  ⟨200,240,false,18⟩,
  ⟨208,392,false,23⟩,
  ⟨224,392,false,23⟩,
  ⟨259,392,false,23⟩,
  ⟨268,385,false,23⟩,
  ⟨304,392,false,23⟩,
  ⟨321,392,false,23⟩,
  ⟨322,392,false,23⟩,
  ⟨323,328,false,12⟩,
  ⟨324,368,false,17⟩,
  ⟨336,392,false,23⟩,
  ⟨352,392,false,23⟩,
  ⟨386,396,false,19⟩,
  ⟨387,392,false,19⟩,
  ⟨392,432,false,19⟩,
  ⟨392,449,false,19⟩,
  ⟨392,450,false,19⟩,
  ⟨392,464,false,19⟩,
  ⟨392,480,false,19⟩
]
def triFixedProof30_15 : TriFixedProof triFixedMasks30 [(392,true), (400,false), (416,false)] :=
  .leaf triFixedVars30_15 triFixedRows30_15 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow30, a∈triFixedVars30_15) _ (triFixedLowCover30 _ h hx))
#print axioms triFixedProof30_15
end UnionClosedBoundary.FiniteMask
