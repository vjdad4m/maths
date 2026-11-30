import CardinalityElevenThreeFiveFixed20Leaf3
import CardinalityElevenThreeFiveFixed20Leaf4
import CardinalityElevenThreeFiveFixed20Leaf5

namespace UnionClosedBoundary.FiniteMask
def triFixedProof20_2 : TriFixedProof triFixedMasks20 [(224,false)] := .split 208 triFixedProof20_3 triFixedProof20_4
def triFixedProof20_1 : TriFixedProof triFixedMasks20 [] := .split 224 triFixedProof20_2 triFixedProof20_5
def triExactCert20 : TriFixedProof triFixedKey20.masks [] := by rw [triFixedMaskOK20]; exact triFixedProof20_1
#print axioms triExactCert20
end UnionClosedBoundary.FiniteMask
