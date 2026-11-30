import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey22 : TriFiveProfile := ⟨2,2,2,1⟩
def triFiveCert22 : TriFiveCertified triFiveKey22 where
  xs := [7, 11, 13, 14, 15, 19, 28, 35, 44, 49, 50, 51, 52, 56, 60, 63, 67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 88, 92, 95, 97, 98, 99, 100, 104, 108, 111, 112, 113, 114, 115, 116, 119, 120, 123, 124, 125, 126, 127]
  rows := [
    ⟨7,50,false,23⟩,
    ⟨11,44,false,7⟩,
    ⟨11,51,false,2⟩,
    ⟨11,56,false,14⟩,
    ⟨13,19,false,23⟩,
    ⟨14,35,false,17⟩,
    ⟨14,52,false,6⟩,
    ⟨15,35,false,6⟩,
    ⟨15,44,false,12⟩,
    ⟨15,49,true,1⟩,
    ⟨28,69,false,23⟩,
    ⟨44,77,false,3⟩,
    ⟨44,79,true,1⟩,
    ⟨49,60,false,19⟩,
    ⟨49,73,false,3⟩,
    ⟨51,52,false,17⟩,
    ⟨56,98,false,9⟩,
    ⟨67,88,false,4⟩,
    ⟨67,104,false,19⟩,
    ⟨70,104,false,4⟩,
    ⟨70,112,false,18⟩,
    ⟨70,115,true,1⟩,
    ⟨71,97,false,19⟩,
    ⟨73,83,false,16⟩,
    ⟨73,108,false,4⟩,
    ⟨74,112,false,5⟩,
    ⟨74,120,false,18⟩,
    ⟨75,88,false,19⟩,
    ⟨76,82,false,5⟩,
    ⟨76,97,false,4⟩,
    ⟨76,98,false,14⟩,
    ⟨77,108,false,15⟩,
    ⟨77,124,true,1⟩,
    ⟨78,82,false,18⟩,
    ⟨78,124,true,1⟩,
    ⟨81,92,false,19⟩,
    ⟨81,100,false,4⟩,
    ⟨83,84,false,3⟩,
    ⟨84,114,false,19⟩,
    ⟨84,79,true,1⟩,
    ⟨99,100,false,19⟩,
    ⟨113,116,false,19⟩,
    ⟨120,115,true,1⟩,
    ⟨79,115,true,9⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert22
end UnionClosedBoundary.FiniteMask
