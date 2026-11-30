import CardinalityElevenThreeFiveFixed21Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars21_6 : List ℕ := [13, 21, 25, 28, 29, 38, 56, 70, 88, 98, 100, 102, 104, 112, 120, 133, 134, 137, 140, 141, 145, 148, 149, 152, 153, 156, 157, 162, 164, 166, 168, 176, 184, 194, 196, 198, 200, 208, 216, 224, 226, 228, 230, 232, 240, 248, 255]
private def triFixedRows21_6 : List TriRow := [
  ⟨21,208,false,23⟩,
  ⟨25,208,false,23⟩,
  ⟨28,208,false,23⟩,
  ⟨38,176,false,22⟩,
  ⟨56,145,false,23⟩,
  ⟨70,208,false,23⟩,
  ⟨98,208,false,23⟩,
  ⟨100,208,false,23⟩,
  ⟨102,112,false,19⟩,
  ⟨104,196,false,23⟩,
  ⟨133,208,false,23⟩,
  ⟨134,208,false,23⟩,
  ⟨137,208,false,23⟩,
  ⟨140,208,false,23⟩,
  ⟨141,200,false,19⟩,
  ⟨149,208,false,19⟩,
  ⟨152,194,false,18⟩,
  ⟨153,208,false,19⟩,
  ⟨156,208,false,19⟩,
  ⟨162,208,false,23⟩,
  ⟨164,208,false,23⟩,
  ⟨198,208,false,19⟩,
  ⟨208,226,false,19⟩,
  ⟨208,228,false,19⟩,
  ⟨157,230,true,23⟩
]
def triFixedProof21_6 : TriFixedProof triFixedMasks21 [(208,true), (224,false)] :=
  .leaf triFixedVars21_6 triFixedRows21_6 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow21, a∈triFixedVars21_6) _ (triFixedLowCover21 _ h hx))
#print axioms triFixedProof21_6
end UnionClosedBoundary.FiniteMask
