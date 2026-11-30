import CardinalityElevenThreeFiveFixed10Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars10_1 : List ℕ := [25, 26, 41, 49, 56, 57, 73, 81, 88, 89, 97, 100, 104, 105, 112, 113, 120, 121, 138, 146, 152, 154, 164, 196, 224, 228, 251, 253, 254, 266, 274, 280, 282, 292, 324, 352, 356, 379, 381, 382, 386, 388, 392, 394, 400, 402, 408, 410, 414, 416, 420, 442, 443, 446, 448, 452, 474, 475, 477, 478, 480, 484, 486, 490, 491, 492, 493, 494, 499, 501, 502, 505, 506, 507, 508, 509, 510]
private def triFixedRows10_1 : List TriRow := [
  ⟨25,274,false,21⟩,
  ⟨26,89,false,4⟩,
  ⟨26,112,false,18⟩,
  ⟨41,100,false,4⟩,
  ⟨41,410,true,9⟩,
  ⟨41,484,true,9⟩,
  ⟨49,164,false,22⟩,
  ⟨56,146,false,20⟩,
  ⟨56,400,false,2⟩,
  ⟨57,152,false,18⟩,
  ⟨73,138,false,22⟩,
  ⟨81,224,false,4⟩,
  ⟨81,410,true,9⟩,
  ⟨81,484,true,9⟩,
  ⟨88,196,false,22⟩,
  ⟨89,152,false,5⟩,
  ⟨89,452,true,7⟩,
  ⟨97,292,false,10⟩,
  ⟨97,324,false,12⟩,
  ⟨100,120,false,18⟩,
  ⟨104,416,false,22⟩,
  ⟨105,224,false,8⟩,
  ⟨105,386,true,9⟩,
  ⟨112,356,false,2⟩,
  ⟨113,224,false,9⟩,
  ⟨113,402,true,7⟩,
  ⟨146,121,true,3⟩,
  ⟨154,228,true,9⟩,
  ⟨154,121,true,6⟩,
  ⟨228,121,true,9⟩,
  ⟨266,352,false,22⟩,
  ⟨280,388,false,22⟩,
  ⟨282,356,true,8⟩,
  ⟨282,121,true,9⟩,
  ⟨292,121,true,1⟩,
  ⟨292,410,true,9⟩,
  ⟨324,410,true,9⟩,
  ⟨352,394,true,1⟩,
  ⟨356,121,true,8⟩,
  ⟨386,452,false,11⟩,
  ⟨386,484,true,1⟩,
  ⟨388,410,true,1⟩,
  ⟨392,452,false,1⟩,
  ⟨392,480,false,9⟩,
  ⟨392,121,true,9⟩,
  ⟨392,484,true,1⟩,
  ⟨394,448,false,9⟩,
  ⟨394,484,true,9⟩,
  ⟨400,420,false,19⟩,
  ⟨402,448,false,3⟩,
  ⟨402,484,true,9⟩,
  ⟨408,448,false,10⟩,
  ⟨408,484,true,9⟩,
  ⟨416,410,true,1⟩,
  ⟨448,410,true,1⟩,
  ⟨480,410,true,9⟩,
  ⟨121,410,true,23⟩,
  ⟨121,484,true,23⟩,
  ⟨410,484,true,23⟩
]
def triFixedProof10_1 : TriFixedProof triFixedMasks10 [] :=
  .leaf triFixedVars10_1 triFixedRows10_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow10, a∈triFixedVars10_1) _ (triFixedLowCover10 _ h hx))
#print axioms triFixedProof10_1
end UnionClosedBoundary.FiniteMask
