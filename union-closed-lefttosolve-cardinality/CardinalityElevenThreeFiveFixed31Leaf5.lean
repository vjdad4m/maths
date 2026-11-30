import CardinalityElevenThreeFiveFixed31Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars31_5 : List ℕ := [35, 52, 56, 67, 84, 88, 97, 98, 99, 100, 104, 112, 116, 119, 120, 123, 131, 148, 152, 161, 162, 163, 164, 168, 176, 180, 184, 193, 194, 195, 196, 200, 208, 212, 215, 216, 219, 224, 225, 226, 227, 228, 231, 232, 235, 240, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252]
private def triFixedRows31_5 : List TriRow := [
  ⟨35,52,false,22⟩,
  ⟨56,67,true,1⟩,
  ⟨56,98,false,21⟩,
  ⟨56,100,false,1⟩,
  ⟨67,84,false,8⟩,
  ⟨67,100,false,4⟩,
  ⟨67,104,false,10⟩,
  ⟨84,104,false,12⟩,
  ⟨84,152,false,4⟩,
  ⟨88,116,false,18⟩,
  ⟨88,193,false,4⟩,
  ⟨88,195,true,1⟩,
  ⟨97,120,false,19⟩,
  ⟨97,168,false,2⟩,
  ⟨97,244,true,1⟩,
  ⟨97,248,true,1⟩,
  ⟨98,248,true,1⟩,
  ⟨99,100,false,18⟩,
  ⟨99,116,true,1⟩,
  ⟨104,227,true,1⟩,
  ⟨112,161,false,4⟩,
  ⟨112,193,false,19⟩,
  ⟨131,152,false,19⟩,
  ⟨131,176,false,4⟩,
  ⟨148,162,false,4⟩,
  ⟨148,168,false,2⟩,
  ⟨148,184,false,15⟩,
  ⟨148,195,true,1⟩,
  ⟨161,180,false,19⟩,
  ⟨162,240,false,18⟩,
  ⟨162,244,true,1⟩,
  ⟨163,168,false,18⟩,
  ⟨164,184,false,3⟩,
  ⟨164,195,true,1⟩,
  ⟨164,232,false,19⟩,
  ⟨176,226,false,19⟩,
  ⟨212,216,false,19⟩,
  ⟨225,228,false,19⟩,
  ⟨240,227,true,1⟩,
  ⟨227,244,true,9⟩,
  ⟨227,248,true,9⟩,
  ⟨244,248,true,1⟩
]
def triFixedProof31_5 : TriFixedProof triFixedMasks31 [(194,false), (196,false), (200,false), (208,false)] :=
  .leaf triFixedVars31_5 triFixedRows31_5 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow31, a∈triFixedVars31_5) _ (triFixedLowCover31 _ h hx))
#print axioms triFixedProof31_5
end UnionClosedBoundary.FiniteMask
