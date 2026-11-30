import CardinalityElevenThreeFiveFixed30Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars30_13 : List ℕ := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 336, 352, 368, 385, 386, 387, 388, 392, 396, 400, 416, 432, 448, 449, 450, 451, 452, 456, 460, 464, 480, 496]
private def triFixedRows30_13 : List TriRow := [
  ⟨67,112,false,22⟩,
  ⟨76,321,false,12⟩,
  ⟨140,386,false,23⟩,
  ⟨176,386,false,23⟩,
  ⟨193,240,false,18⟩,
  ⟨194,204,false,13⟩,
  ⟨196,386,false,23⟩,
  ⟨200,386,false,23⟩,
  ⟨208,386,false,23⟩,
  ⟨224,386,false,23⟩,
  ⟨268,386,false,23⟩,
  ⟨304,386,false,23⟩,
  ⟨322,368,false,17⟩,
  ⟨324,386,false,23⟩,
  ⟨328,386,false,23⟩,
  ⟨336,386,false,23⟩,
  ⟨352,386,false,23⟩,
  ⟨386,396,false,19⟩,
  ⟨386,432,false,19⟩,
  ⟨386,452,false,19⟩,
  ⟨386,456,false,19⟩,
  ⟨386,464,false,19⟩,
  ⟨386,480,false,19⟩
]
def triFixedProof30_13 : TriFixedProof triFixedMasks30 [(386,true), (388,false), (392,false), (400,false), (416,false)] :=
  .leaf triFixedVars30_13 triFixedRows30_13 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow30, a∈triFixedVars30_13) _ (triFixedLowCover30 _ h hx))
#print axioms triFixedProof30_13
end UnionClosedBoundary.FiniteMask
