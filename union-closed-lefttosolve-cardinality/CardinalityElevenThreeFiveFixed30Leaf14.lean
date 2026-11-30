import CardinalityElevenThreeFiveFixed30Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars30_14 : List ℕ := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 336, 352, 368, 385, 386, 387, 388, 392, 396, 400, 416, 432, 448, 449, 450, 451, 452, 456, 460, 464, 480, 496]
private def triFixedRows30_14 : List TriRow := [
  ⟨131,388,false,23⟩,
  ⟨140,385,false,22⟩,
  ⟨176,388,false,23⟩,
  ⟨193,388,false,23⟩,
  ⟨194,388,false,23⟩,
  ⟨195,200,false,18⟩,
  ⟨196,240,false,18⟩,
  ⟨208,388,false,23⟩,
  ⟨224,388,false,23⟩,
  ⟨259,388,false,23⟩,
  ⟨268,386,false,23⟩,
  ⟨304,388,false,23⟩,
  ⟨321,388,false,23⟩,
  ⟨322,388,false,23⟩,
  ⟨323,328,false,17⟩,
  ⟨336,388,false,23⟩,
  ⟨352,388,false,23⟩,
  ⟨387,388,false,19⟩,
  ⟨388,432,false,19⟩,
  ⟨388,449,false,19⟩,
  ⟨388,450,false,19⟩,
  ⟨388,464,false,19⟩,
  ⟨388,480,false,19⟩
]
def triFixedProof30_14 : TriFixedProof triFixedMasks30 [(388,true), (392,false), (400,false), (416,false)] :=
  .leaf triFixedVars30_14 triFixedRows30_14 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow30, a∈triFixedVars30_14) _ (triFixedLowCover30 _ h hx))
#print axioms triFixedProof30_14
end UnionClosedBoundary.FiniteMask
