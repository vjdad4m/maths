import CardinalityElevenThreeFiveFixed31Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars31_6 : List ℕ := [35, 52, 56, 67, 84, 88, 97, 98, 99, 100, 104, 112, 116, 120, 131, 148, 152, 161, 162, 163, 164, 168, 176, 180, 184, 193, 194, 195, 196, 200, 208, 212, 216, 224, 225, 226, 227, 228, 232, 240, 244, 248]
private def triFixedRows31_6 : List TriRow := [
  ⟨35,52,false,23⟩,
  ⟨56,98,false,13⟩,
  ⟨84,194,false,23⟩,
  ⟨88,194,false,23⟩,
  ⟨97,120,false,16⟩,
  ⟨100,194,false,23⟩,
  ⟨104,194,false,23⟩,
  ⟨112,194,false,23⟩,
  ⟨148,194,false,23⟩,
  ⟨152,194,false,23⟩,
  ⟨161,180,false,18⟩,
  ⟨162,184,false,13⟩,
  ⟨164,194,false,23⟩,
  ⟨168,194,false,23⟩,
  ⟨176,194,false,23⟩,
  ⟨194,212,false,19⟩,
  ⟨194,216,false,19⟩,
  ⟨194,228,false,19⟩,
  ⟨194,232,false,19⟩,
  ⟨194,240,false,19⟩
]
def triFixedProof31_6 : TriFixedProof triFixedMasks31 [(194,true), (196,false), (200,false), (208,false)] :=
  .leaf triFixedVars31_6 triFixedRows31_6 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow31, a∈triFixedVars31_6) _ (triFixedLowCover31 _ h hx))
#print axioms triFixedProof31_6
end UnionClosedBoundary.FiniteMask
