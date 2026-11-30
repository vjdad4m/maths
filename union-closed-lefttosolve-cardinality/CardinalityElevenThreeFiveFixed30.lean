import CardinalityElevenThreeFiveFixed30Leaf9
import CardinalityElevenThreeFiveFixed30Leaf10
import CardinalityElevenThreeFiveFixed30Leaf11
import CardinalityElevenThreeFiveFixed30Leaf12
import CardinalityElevenThreeFiveFixed30Leaf13
import CardinalityElevenThreeFiveFixed30Leaf14
import CardinalityElevenThreeFiveFixed30Leaf15
import CardinalityElevenThreeFiveFixed30Leaf16
import CardinalityElevenThreeFiveFixed30Leaf17

namespace UnionClosedBoundary.FiniteMask
def triFixedProof30_8 : TriFixedProof triFixedMasks30 [(336,false), (352,false), (386,false), (388,false), (392,false), (400,false), (416,false)] := .split 328 triFixedProof30_9 triFixedProof30_10
def triFixedProof30_7 : TriFixedProof triFixedMasks30 [(352,false), (386,false), (388,false), (392,false), (400,false), (416,false)] := .split 336 triFixedProof30_8 triFixedProof30_11
def triFixedProof30_6 : TriFixedProof triFixedMasks30 [(386,false), (388,false), (392,false), (400,false), (416,false)] := .split 352 triFixedProof30_7 triFixedProof30_12
def triFixedProof30_5 : TriFixedProof triFixedMasks30 [(388,false), (392,false), (400,false), (416,false)] := .split 386 triFixedProof30_6 triFixedProof30_13
def triFixedProof30_4 : TriFixedProof triFixedMasks30 [(392,false), (400,false), (416,false)] := .split 388 triFixedProof30_5 triFixedProof30_14
def triFixedProof30_3 : TriFixedProof triFixedMasks30 [(400,false), (416,false)] := .split 392 triFixedProof30_4 triFixedProof30_15
def triFixedProof30_2 : TriFixedProof triFixedMasks30 [(416,false)] := .split 400 triFixedProof30_3 triFixedProof30_16
def triFixedProof30_1 : TriFixedProof triFixedMasks30 [] := .split 416 triFixedProof30_2 triFixedProof30_17
def triExactCert30 : TriFixedProof triFixedKey30.masks [] := by rw [triFixedMaskOK30]; exact triFixedProof30_1
#print axioms triExactCert30
end UnionClosedBoundary.FiniteMask
