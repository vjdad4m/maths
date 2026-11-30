import CardinalityElevenThreeFiveFixed21Leaf4
import CardinalityElevenThreeFiveFixed21Leaf5
import CardinalityElevenThreeFiveFixed21Leaf6
import CardinalityElevenThreeFiveFixed21Leaf7

namespace UnionClosedBoundary.FiniteMask
def triFixedProof21_3 : TriFixedProof triFixedMasks21 [(208,false), (224,false)] := .split 200 triFixedProof21_4 triFixedProof21_5
def triFixedProof21_2 : TriFixedProof triFixedMasks21 [(224,false)] := .split 208 triFixedProof21_3 triFixedProof21_6
def triFixedProof21_1 : TriFixedProof triFixedMasks21 [] := .split 224 triFixedProof21_2 triFixedProof21_7
def triExactCert21 : TriFixedProof triFixedKey21.masks [] := by rw [triFixedMaskOK21]; exact triFixedProof21_1
#print axioms triExactCert21
end UnionClosedBoundary.FiniteMask
