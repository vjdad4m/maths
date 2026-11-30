import CardinalityElevenThreeFiveFixed31Leaf5
import CardinalityElevenThreeFiveFixed31Leaf6
import CardinalityElevenThreeFiveFixed31Leaf7
import CardinalityElevenThreeFiveFixed31Leaf8
import CardinalityElevenThreeFiveFixed31Leaf9

namespace UnionClosedBoundary.FiniteMask
def triFixedProof31_4 : TriFixedProof triFixedMasks31 [(196,false), (200,false), (208,false)] := .split 194 triFixedProof31_5 triFixedProof31_6
def triFixedProof31_3 : TriFixedProof triFixedMasks31 [(200,false), (208,false)] := .split 196 triFixedProof31_4 triFixedProof31_7
def triFixedProof31_2 : TriFixedProof triFixedMasks31 [(208,false)] := .split 200 triFixedProof31_3 triFixedProof31_8
def triFixedProof31_1 : TriFixedProof triFixedMasks31 [] := .split 208 triFixedProof31_2 triFixedProof31_9
def triExactCert31 : TriFixedProof triFixedKey31.masks [] := by rw [triFixedMaskOK31]; exact triFixedProof31_1
#print axioms triExactCert31
end UnionClosedBoundary.FiniteMask
