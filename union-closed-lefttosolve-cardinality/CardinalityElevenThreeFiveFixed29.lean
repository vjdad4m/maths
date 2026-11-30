import CardinalityElevenThreeFiveFixed29Leaf3
import CardinalityElevenThreeFiveFixed29Leaf4
import CardinalityElevenThreeFiveFixed29Leaf5

namespace UnionClosedBoundary.FiniteMask
def triFixedProof29_2 : TriFixedProof triFixedMasks29 [(112,false)] := .split 104 triFixedProof29_3 triFixedProof29_4
def triFixedProof29_1 : TriFixedProof triFixedMasks29 [] := .split 112 triFixedProof29_2 triFixedProof29_5
def triExactCert29 : TriFixedProof triFixedKey29.masks [] := by rw [triFixedMaskOK29]; exact triFixedProof29_1
#print axioms triExactCert29
end UnionClosedBoundary.FiniteMask
