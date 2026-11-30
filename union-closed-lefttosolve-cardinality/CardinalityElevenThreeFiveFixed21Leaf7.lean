import CardinalityElevenThreeFiveFixed21Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars21_7 : List ℕ := [13, 21, 25, 28, 29, 38, 56, 70, 88, 98, 100, 102, 104, 112, 120, 127, 133, 134, 137, 140, 141, 145, 148, 149, 152, 153, 156, 157, 162, 164, 166, 168, 176, 184, 191, 194, 196, 198, 200, 208, 216, 223, 224, 226, 228, 230, 232, 238, 239, 240, 246, 247, 248, 250, 253, 254, 255]
private def triFixedRows21_7 : List TriRow := [
  ⟨13,38,false,17⟩,
  ⟨13,230,true,3⟩,
  ⟨21,38,false,4⟩,
  ⟨21,88,false,4⟩,
  ⟨21,100,false,3⟩,
  ⟨21,230,true,9⟩,
  ⟨25,168,false,8⟩,
  ⟨25,184,false,12⟩,
  ⟨28,200,false,23⟩,
  ⟨29,56,false,2⟩,
  ⟨29,88,false,5⟩,
  ⟨29,102,true,9⟩,
  ⟨56,98,false,21⟩,
  ⟨70,88,false,13⟩,
  ⟨70,157,true,9⟩,
  ⟨100,120,false,19⟩,
  ⟨102,104,false,9⟩,
  ⟨104,228,false,14⟩,
  ⟨112,194,false,23⟩,
  ⟨133,224,false,23⟩,
  ⟨134,152,false,19⟩,
  ⟨137,224,false,23⟩,
  ⟨140,224,false,23⟩,
  ⟨141,196,false,13⟩,
  ⟨141,230,true,6⟩,
  ⟨145,224,false,23⟩,
  ⟨148,224,false,23⟩,
  ⟨149,164,false,19⟩,
  ⟨152,164,false,4⟩,
  ⟨153,176,false,14⟩,
  ⟨153,208,false,4⟩,
  ⟨156,176,false,8⟩,
  ⟨156,216,false,10⟩,
  ⟨162,184,false,4⟩,
  ⟨162,232,false,18⟩,
  ⟨166,168,false,9⟩,
  ⟨166,157,true,9⟩,
  ⟨168,228,false,5⟩,
  ⟨196,216,false,8⟩,
  ⟨198,208,false,19⟩,
  ⟨224,157,true,9⟩,
  ⟨226,240,false,18⟩,
  ⟨226,248,true,1⟩,
  ⟨232,230,true,1⟩,
  ⟨240,230,true,1⟩,
  ⟨157,230,true,23⟩,
  ⟨230,248,true,9⟩
]
def triFixedProof21_7 : TriFixedProof triFixedMasks21 [(224,true)] :=
  .leaf triFixedVars21_7 triFixedRows21_7 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow21, a∈triFixedVars21_7) _ (triFixedLowCover21 _ h hx))
#print axioms triFixedProof21_7
end UnionClosedBoundary.FiniteMask
