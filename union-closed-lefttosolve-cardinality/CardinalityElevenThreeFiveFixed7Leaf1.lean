import CardinalityElevenThreeFiveFixed7Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars7_1 : List ℕ := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 104, 112, 127, 168, 176, 200, 208, 223, 224, 232, 240, 253, 254, 255, 296, 304, 319, 328, 336, 351, 352, 360, 368, 381, 383, 392, 400, 415, 416, 424, 432, 447, 448, 456, 464, 479, 480, 488, 494, 495, 496, 499, 501, 502, 503, 505, 506, 507, 508, 509, 510, 511]
private def triFixedRows7_1 : List TriRow := [
  ⟨7,496,true,10⟩,
  ⟨13,496,true,12⟩,
  ⟨14,328,false,12⟩,
  ⟨14,488,true,9⟩,
  ⟨15,488,true,19⟩,
  ⟨19,488,true,14⟩,
  ⟨19,496,true,9⟩,
  ⟨21,488,true,11⟩,
  ⟨21,496,true,9⟩,
  ⟨22,232,true,9⟩,
  ⟨22,496,true,9⟩,
  ⟨23,496,true,13⟩,
  ⟨25,488,true,9⟩,
  ⟨26,208,false,14⟩,
  ⟨26,488,true,9⟩,
  ⟨28,392,false,14⟩,
  ⟨28,488,true,9⟩,
  ⟨29,240,true,9⟩,
  ⟨29,368,true,9⟩,
  ⟨30,480,true,10⟩,
  ⟨30,488,true,9⟩,
  ⟨104,176,false,16⟩,
  ⟨112,360,false,9⟩,
  ⟨112,31,true,9⟩,
  ⟨168,304,false,16⟩,
  ⟨200,336,false,20⟩,
  ⟨208,31,true,9⟩,
  ⟨224,31,true,16⟩,
  ⟨296,432,false,14⟩,
  ⟨296,31,true,9⟩,
  ⟨328,31,true,9⟩,
  ⟨352,31,true,15⟩,
  ⟨400,31,true,9⟩,
  ⟨416,31,true,22⟩,
  ⟨448,31,true,19⟩,
  ⟨456,464,false,13⟩,
  ⟨31,488,true,61⟩
]
def triFixedProof7_1 : TriFixedProof triFixedMasks7 [] :=
  .leaf triFixedVars7_1 triFixedRows7_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow7, a∈triFixedVars7_1) _ (triFixedLowCover7 _ h hx))
#print axioms triFixedProof7_1
end UnionClosedBoundary.FiniteMask
