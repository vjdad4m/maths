import CardinalityElevenThreeFiveFixed26Leaf3
import CardinalityElevenThreeFiveFixed26Leaf4
import CardinalityElevenThreeFiveFixed26Leaf5

namespace UnionClosedBoundary.FiniteMask
def triFixedProof26_2 : TriFixedProof triFixedMasks26 [(448,false)] := .split 416 triFixedProof26_3 triFixedProof26_4
def triFixedProof26_1 : TriFixedProof triFixedMasks26 [] := .split 448 triFixedProof26_2 triFixedProof26_5
def triExactCert26 : TriFixedProof triFixedKey26.masks [] := by rw [triFixedMaskOK26]; exact triFixedProof26_1
#print axioms triExactCert26
end UnionClosedBoundary.FiniteMask
