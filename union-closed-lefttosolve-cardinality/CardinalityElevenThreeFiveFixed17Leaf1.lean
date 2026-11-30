import CardinalityElevenThreeFiveFixed17Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars17_1 : List ℕ := [19, 35, 49, 50, 51, 76, 112, 140, 176, 196, 200, 204, 208, 224, 240, 259, 268, 273, 274, 275, 289, 290, 291, 304, 305, 306, 307, 324, 328, 332, 336, 352, 368, 375, 379, 383, 388, 392, 396, 400, 416, 432, 439, 443, 447, 448, 452, 456, 460, 464, 479, 480, 494, 495, 496, 499, 503, 507, 508, 509, 510, 511]
private def triFixedRows17_1 : List TriRow := [
  ⟨19,460,true,22⟩,
  ⟨35,460,true,23⟩,
  ⟨49,352,false,12⟩,
  ⟨49,460,true,11⟩,
  ⟨50,460,true,23⟩,
  ⟨51,176,false,19⟩,
  ⟨76,208,false,19⟩,
  ⟨112,324,false,14⟩,
  ⟨140,307,true,23⟩,
  ⟨196,240,false,18⟩,
  ⟨204,224,false,18⟩,
  ⟨259,352,false,11⟩,
  ⟨268,304,false,12⟩,
  ⟨273,448,false,12⟩,
  ⟨274,432,false,14⟩,
  ⟨275,336,false,18⟩,
  ⟨289,448,false,11⟩,
  ⟨290,480,false,13⟩,
  ⟨290,460,true,9⟩,
  ⟨291,416,false,19⟩,
  ⟨304,328,false,11⟩,
  ⟨305,460,true,12⟩,
  ⟨306,368,false,17⟩,
  ⟨324,307,true,9⟩,
  ⟨328,307,true,9⟩,
  ⟨332,307,true,19⟩,
  ⟨388,464,false,10⟩,
  ⟨388,307,true,9⟩,
  ⟨392,307,true,9⟩,
  ⟨396,400,false,19⟩,
  ⟨452,307,true,18⟩,
  ⟨456,307,true,19⟩,
  ⟨307,460,true,61⟩,
  ⟨307,496,true,9⟩,
  ⟨460,496,true,9⟩
]
def triFixedProof17_1 : TriFixedProof triFixedMasks17 [] :=
  .leaf triFixedVars17_1 triFixedRows17_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow17, a∈triFixedVars17_1) _ (triFixedLowCover17 _ h hx))
#print axioms triFixedProof17_1
end UnionClosedBoundary.FiniteMask
