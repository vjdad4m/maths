import CardinalityElevenThreeFiveFixed9Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars9_1 : List ℕ := [11, 19, 25, 26, 27, 35, 41, 42, 43, 49, 50, 51, 56, 57, 58, 59, 76, 112, 127, 140, 176, 191, 196, 200, 204, 208, 224, 240, 251, 255, 268, 304, 319, 324, 328, 332, 336, 352, 368, 379, 383, 388, 392, 396, 400, 416, 432, 443, 447, 448, 452, 456, 460, 463, 464, 477, 478, 479, 480, 491, 493, 494, 495, 496, 499, 505, 506, 507, 508, 509, 510, 511]
private def triFixedRows9_1 : List TriRow := [
  ⟨11,460,true,9⟩,
  ⟨19,336,false,11⟩,
  ⟨19,460,true,11⟩,
  ⟨25,112,false,12⟩,
  ⟨25,460,true,9⟩,
  ⟨26,460,true,9⟩,
  ⟨26,496,true,9⟩,
  ⟨27,460,true,12⟩,
  ⟨35,460,true,13⟩,
  ⟨35,496,true,9⟩,
  ⟨41,76,false,9⟩,
  ⟨41,460,true,9⟩,
  ⟨42,352,false,13⟩,
  ⟨42,460,true,9⟩,
  ⟨43,448,true,9⟩,
  ⟨43,460,true,10⟩,
  ⟨49,460,true,22⟩,
  ⟨50,460,true,18⟩,
  ⟨57,112,false,9⟩,
  ⟨57,496,true,9⟩,
  ⟨58,304,false,10⟩,
  ⟨76,59,true,9⟩,
  ⟨140,416,false,13⟩,
  ⟨140,59,true,9⟩,
  ⟨176,196,false,10⟩,
  ⟨200,240,false,10⟩,
  ⟨204,59,true,19⟩,
  ⟨208,388,false,10⟩,
  ⟨208,59,true,9⟩,
  ⟨224,324,false,18⟩,
  ⟨268,59,true,9⟩,
  ⟨304,328,false,12⟩,
  ⟨328,368,false,11⟩,
  ⟨332,59,true,18⟩,
  ⟨368,59,true,8⟩,
  ⟨388,432,false,9⟩,
  ⟨392,480,false,19⟩,
  ⟨396,59,true,19⟩,
  ⟨400,456,false,10⟩,
  ⟨416,456,false,9⟩,
  ⟨432,59,true,9⟩,
  ⟨452,464,false,16⟩,
  ⟨59,460,true,61⟩,
  ⟨59,496,true,23⟩,
  ⟨460,496,true,9⟩
]
def triFixedProof9_1 : TriFixedProof triFixedMasks9 [] :=
  .leaf triFixedVars9_1 triFixedRows9_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow9, a∈triFixedVars9_1) _ (triFixedLowCover9 _ h hx))
#print axioms triFixedProof9_1
end UnionClosedBoundary.FiniteMask
