import CardinalityElevenThreeFiveFixed21Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars21_4 : List ℕ := [13, 21, 25, 28, 29, 38, 56, 63, 70, 88, 95, 98, 100, 102, 104, 112, 120, 125, 126, 127, 133, 134, 137, 140, 141, 145, 148, 149, 152, 153, 156, 157, 159, 162, 164, 166, 168, 176, 184, 187, 189, 190, 191, 194, 196, 198, 200, 208, 216, 221, 222, 223, 224, 226, 228, 230, 231, 232, 235, 238, 239, 240, 243, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
private def triFixedRows21_4 : List TriRow := [
  ⟨13,70,false,6⟩,
  ⟨13,196,false,4⟩,
  ⟨13,230,true,9⟩,
  ⟨21,56,false,7⟩,
  ⟨21,88,false,6⟩,
  ⟨21,176,false,6⟩,
  ⟨25,120,false,16⟩,
  ⟨25,162,true,1⟩,
  ⟨25,168,false,6⟩,
  ⟨28,100,false,5⟩,
  ⟨28,102,true,1⟩,
  ⟨28,120,false,2⟩,
  ⟨28,164,false,13⟩,
  ⟨28,184,false,1⟩,
  ⟨28,198,true,1⟩,
  ⟨29,38,true,1⟩,
  ⟨29,70,true,1⟩,
  ⟨29,88,false,7⟩,
  ⟨29,98,true,9⟩,
  ⟨29,120,true,1⟩,
  ⟨38,104,false,22⟩,
  ⟨56,140,false,16⟩,
  ⟨70,148,false,15⟩,
  ⟨88,98,false,10⟩,
  ⟨98,137,true,1⟩,
  ⟨98,145,true,1⟩,
  ⟨100,168,false,17⟩,
  ⟨100,248,true,1⟩,
  ⟨102,112,false,18⟩,
  ⟨104,162,false,1⟩,
  ⟨112,145,false,5⟩,
  ⟨133,162,false,21⟩,
  ⟨133,176,false,1⟩,
  ⟨133,230,true,1⟩,
  ⟨134,137,false,22⟩,
  ⟨134,157,true,1⟩,
  ⟨140,166,false,7⟩,
  ⟨141,196,false,19⟩,
  ⟨145,164,false,7⟩,
  ⟨145,230,true,9⟩,
  ⟨145,248,true,1⟩,
  ⟨148,198,false,7⟩,
  ⟨148,230,true,1⟩,
  ⟨149,164,false,3⟩,
  ⟨149,176,false,15⟩,
  ⟨152,194,false,23⟩,
  ⟨153,184,false,18⟩,
  ⟨153,226,true,1⟩,
  ⟨156,166,true,1⟩,
  ⟨156,216,false,18⟩,
  ⟨166,157,true,9⟩,
  ⟨176,157,true,1⟩,
  ⟨198,157,true,9⟩,
  ⟨216,157,true,1⟩,
  ⟨226,232,false,17⟩,
  ⟨226,248,true,1⟩,
  ⟨228,240,false,18⟩,
  ⟨232,230,true,1⟩,
  ⟨157,230,true,23⟩,
  ⟨157,248,true,9⟩,
  ⟨230,248,true,9⟩
]
def triFixedProof21_4 : TriFixedProof triFixedMasks21 [(200,false), (208,false), (224,false)] :=
  .leaf triFixedVars21_4 triFixedRows21_4 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow21, a∈triFixedVars21_4) _ (triFixedLowCover21 _ h hx))
#print axioms triFixedProof21_4
end UnionClosedBoundary.FiniteMask
