import CardinalityElevenThreeFiveFixed30Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars30_17 : List ℕ := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 336, 352, 368, 385, 386, 387, 388, 392, 396, 400, 416, 432, 448, 449, 450, 451, 452, 456, 460, 464, 480, 496]
private def triFixedRows30_17 : List TriRow := [
  ⟨67,112,false,22⟩,
  ⟨76,352,false,12⟩,
  ⟨131,416,false,23⟩,
  ⟨140,416,false,23⟩,
  ⟨176,388,false,23⟩,
  ⟨193,416,false,23⟩,
  ⟨194,416,false,23⟩,
  ⟨195,208,false,19⟩,
  ⟨196,416,false,23⟩,
  ⟨200,416,false,23⟩,
  ⟨204,224,false,19⟩,
  ⟨259,416,false,23⟩,
  ⟨268,416,false,23⟩,
  ⟨304,385,false,22⟩,
  ⟨321,416,false,23⟩,
  ⟨322,416,false,23⟩,
  ⟨323,336,false,17⟩,
  ⟨324,416,false,23⟩,
  ⟨328,416,false,23⟩,
  ⟨386,464,false,19⟩,
  ⟨387,416,false,19⟩,
  ⟨392,432,false,19⟩,
  ⟨396,416,false,19⟩,
  ⟨416,449,false,19⟩,
  ⟨416,450,false,19⟩,
  ⟨416,452,false,19⟩,
  ⟨416,456,false,19⟩
]
def triFixedProof30_17 : TriFixedProof triFixedMasks30 [(416,true)] :=
  .leaf triFixedVars30_17 triFixedRows30_17 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow30, a∈triFixedVars30_17) _ (triFixedLowCover30 _ h hx))
#print axioms triFixedProof30_17
end UnionClosedBoundary.FiniteMask
