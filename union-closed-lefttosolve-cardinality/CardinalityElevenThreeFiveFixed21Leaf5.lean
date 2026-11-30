import CardinalityElevenThreeFiveFixed21Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars21_5 : List ℕ := [13, 21, 25, 28, 29, 38, 56, 70, 88, 98, 100, 102, 104, 112, 120, 133, 134, 137, 140, 141, 145, 148, 149, 152, 153, 156, 157, 162, 164, 166, 168, 176, 184, 194, 196, 198, 200, 208, 216, 224, 226, 228, 230, 232, 240, 248, 255]
private def triFixedRows21_5 : List TriRow := [
  ⟨13,200,false,23⟩,
  ⟨25,200,false,23⟩,
  ⟨28,200,false,23⟩,
  ⟨70,200,false,23⟩,
  ⟨98,200,false,23⟩,
  ⟨100,200,false,23⟩,
  ⟨102,104,false,18⟩,
  ⟨133,200,false,23⟩,
  ⟨134,200,false,23⟩,
  ⟨137,232,false,19⟩,
  ⟨141,200,false,19⟩,
  ⟨145,200,false,23⟩,
  ⟨148,200,false,23⟩,
  ⟨149,176,false,19⟩,
  ⟨152,194,false,23⟩,
  ⟨153,200,false,19⟩,
  ⟨156,200,false,19⟩,
  ⟨162,200,false,23⟩,
  ⟨164,200,false,23⟩,
  ⟨196,216,false,19⟩,
  ⟨198,200,false,19⟩,
  ⟨200,226,false,19⟩,
  ⟨200,228,false,19⟩,
  ⟨157,230,true,23⟩
]
def triFixedProof21_5 : TriFixedProof triFixedMasks21 [(200,true), (208,false), (224,false)] :=
  .leaf triFixedVars21_5 triFixedRows21_5 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow21, a∈triFixedVars21_5) _ (triFixedLowCover21 _ h hx))
#print axioms triFixedProof21_5
end UnionClosedBoundary.FiniteMask
