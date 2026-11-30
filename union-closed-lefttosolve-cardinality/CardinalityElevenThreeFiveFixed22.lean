import CardinalityElevenThreeFiveFixed22Leaf7
import CardinalityElevenThreeFiveFixed22Leaf8
import CardinalityElevenThreeFiveFixed22Leaf9
import CardinalityElevenThreeFiveFixed22Leaf10
import CardinalityElevenThreeFiveFixed22Leaf11
import CardinalityElevenThreeFiveFixed22Leaf12
import CardinalityElevenThreeFiveFixed22Leaf16
import CardinalityElevenThreeFiveFixed22Leaf17
import CardinalityElevenThreeFiveFixed22Leaf18
import CardinalityElevenThreeFiveFixed22Leaf19

namespace UnionClosedBoundary.FiniteMask
def triFixedProof22_6 : TriFixedProof triFixedMasks22 [(97,false), (98,false), (100,false), (104,false), (112,false)] := .split 88 triFixedProof22_7 triFixedProof22_8
def triFixedProof22_5 : TriFixedProof triFixedMasks22 [(98,false), (100,false), (104,false), (112,false)] := .split 97 triFixedProof22_6 triFixedProof22_9
def triFixedProof22_4 : TriFixedProof triFixedMasks22 [(100,false), (104,false), (112,false)] := .split 98 triFixedProof22_5 triFixedProof22_10
def triFixedProof22_3 : TriFixedProof triFixedMasks22 [(104,false), (112,false)] := .split 100 triFixedProof22_4 triFixedProof22_11
def triFixedProof22_2 : TriFixedProof triFixedMasks22 [(112,false)] := .split 104 triFixedProof22_3 triFixedProof22_12
def triFixedProof22_15 : TriFixedProof triFixedMasks22 [(100,false), (104,false), (112,true)] := .split 98 triFixedProof22_16 triFixedProof22_17
def triFixedProof22_14 : TriFixedProof triFixedMasks22 [(104,false), (112,true)] := .split 100 triFixedProof22_15 triFixedProof22_18
def triFixedProof22_13 : TriFixedProof triFixedMasks22 [(112,true)] := .split 104 triFixedProof22_14 triFixedProof22_19
def triFixedProof22_1 : TriFixedProof triFixedMasks22 [] := .split 112 triFixedProof22_2 triFixedProof22_13
def triExactCert22 : TriFixedProof triFixedKey22.masks [] := by rw [triFixedMaskOK22]; exact triFixedProof22_1
#print axioms triExactCert22
end UnionClosedBoundary.FiniteMask
