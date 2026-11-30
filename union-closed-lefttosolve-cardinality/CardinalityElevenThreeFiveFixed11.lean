import CardinalityElevenThreeFiveFixed11Leaf5
import CardinalityElevenThreeFiveFixed11Leaf6
import CardinalityElevenThreeFiveFixed11Leaf7
import CardinalityElevenThreeFiveFixed11Leaf8
import CardinalityElevenThreeFiveFixed11Leaf9

namespace UnionClosedBoundary.FiniteMask
def triFixedProof11_4 : TriFixedProof triFixedMasks11 [(196,false), (200,false), (208,false)] := .split 194 triFixedProof11_5 triFixedProof11_6
def triFixedProof11_3 : TriFixedProof triFixedMasks11 [(200,false), (208,false)] := .split 196 triFixedProof11_4 triFixedProof11_7
def triFixedProof11_2 : TriFixedProof triFixedMasks11 [(208,false)] := .split 200 triFixedProof11_3 triFixedProof11_8
def triFixedProof11_1 : TriFixedProof triFixedMasks11 [] := .split 208 triFixedProof11_2 triFixedProof11_9
def triExactCert11 : TriFixedProof triFixedKey11.masks [] := by rw [triFixedMaskOK11]; exact triFixedProof11_1
#print axioms triExactCert11
end UnionClosedBoundary.FiniteMask
