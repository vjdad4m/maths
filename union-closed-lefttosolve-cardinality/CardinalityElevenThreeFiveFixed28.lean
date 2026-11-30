import CardinalityElevenThreeFiveFixed28Leaf5
import CardinalityElevenThreeFiveFixed28Leaf6
import CardinalityElevenThreeFiveFixed28Leaf7
import CardinalityElevenThreeFiveFixed28Leaf8
import CardinalityElevenThreeFiveFixed28Leaf9

namespace UnionClosedBoundary.FiniteMask
def triFixedProof28_4 : TriFixedProof triFixedMasks28 [(200,false), (208,false), (224,false)] := .split 196 triFixedProof28_5 triFixedProof28_6
def triFixedProof28_3 : TriFixedProof triFixedMasks28 [(208,false), (224,false)] := .split 200 triFixedProof28_4 triFixedProof28_7
def triFixedProof28_2 : TriFixedProof triFixedMasks28 [(224,false)] := .split 208 triFixedProof28_3 triFixedProof28_8
def triFixedProof28_1 : TriFixedProof triFixedMasks28 [] := .split 224 triFixedProof28_2 triFixedProof28_9
def triExactCert28 : TriFixedProof triFixedKey28.masks [] := by rw [triFixedMaskOK28]; exact triFixedProof28_1
#print axioms triExactCert28
end UnionClosedBoundary.FiniteMask
