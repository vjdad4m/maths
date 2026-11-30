import CardinalityElevenThreeFiveFixed34Leaf6
import CardinalityElevenThreeFiveFixed34Leaf7
import CardinalityElevenThreeFiveFixed34Leaf8
import CardinalityElevenThreeFiveFixed34Leaf9
import CardinalityElevenThreeFiveFixed34Leaf10
import CardinalityElevenThreeFiveFixed34Leaf11

namespace UnionClosedBoundary.FiniteMask
def triFixedProof34_5 : TriFixedProof triFixedMasks34 [(84,false), (97,false), (98,false), (100,false)] := .split 82 triFixedProof34_6 triFixedProof34_7
def triFixedProof34_4 : TriFixedProof triFixedMasks34 [(97,false), (98,false), (100,false)] := .split 84 triFixedProof34_5 triFixedProof34_8
def triFixedProof34_3 : TriFixedProof triFixedMasks34 [(98,false), (100,false)] := .split 97 triFixedProof34_4 triFixedProof34_9
def triFixedProof34_2 : TriFixedProof triFixedMasks34 [(100,false)] := .split 98 triFixedProof34_3 triFixedProof34_10
def triFixedProof34_1 : TriFixedProof triFixedMasks34 [] := .split 100 triFixedProof34_2 triFixedProof34_11
def triExactCert34 : TriFixedProof triFixedKey34.masks [] := by rw [triFixedMaskOK34]; exact triFixedProof34_1
#print axioms triExactCert34
end UnionClosedBoundary.FiniteMask
