import CardinalityElevenThreeFiveFixed28Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars28_6 : List ℕ := [25, 42, 52, 73, 74, 81, 84, 88, 89, 98, 100, 104, 106, 112, 116, 137, 138, 145, 148, 152, 153, 162, 164, 168, 170, 176, 180, 193, 194, 196, 200, 201, 202, 208, 209, 212, 216, 217, 224, 226, 228, 232, 234, 240, 244]
private def triFixedRows28_6 : List TriRow := [
  ⟨25,52,false,19⟩,
  ⟨73,196,false,23⟩,
  ⟨74,196,false,23⟩,
  ⟨81,196,false,23⟩,
  ⟨88,196,false,23⟩,
  ⟨98,196,false,23⟩,
  ⟨100,106,false,19⟩,
  ⟨104,196,false,23⟩,
  ⟨112,193,false,19⟩,
  ⟨137,196,false,23⟩,
  ⟨138,196,false,23⟩,
  ⟨145,196,false,23⟩,
  ⟨148,194,false,22⟩,
  ⟨152,196,false,23⟩,
  ⟨162,196,false,23⟩,
  ⟨168,196,false,23⟩,
  ⟨196,201,false,19⟩,
  ⟨196,202,false,19⟩,
  ⟨196,209,false,19⟩,
  ⟨196,216,false,19⟩,
  ⟨196,226,false,19⟩,
  ⟨196,232,false,19⟩
]
def triFixedProof28_6 : TriFixedProof triFixedMasks28 [(196,true), (200,false), (208,false), (224,false)] :=
  .leaf triFixedVars28_6 triFixedRows28_6 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow28, a∈triFixedVars28_6) _ (triFixedLowCover28 _ h hx))
#print axioms triFixedProof28_6
end UnionClosedBoundary.FiniteMask
