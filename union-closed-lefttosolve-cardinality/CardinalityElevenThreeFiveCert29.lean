import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey29 : TriFiveProfile := ⟨1,1,2,2⟩
def triFiveCert29 : TriFiveCertified triFiveKey29 where
  xs := [7, 26, 28, 35, 37, 38, 39, 42, 44, 50, 52, 56, 58, 60, 63, 67, 69, 70, 71, 74, 76, 82, 84, 88, 90, 92, 97, 98, 99, 100, 101, 102, 103, 104, 106, 108, 111, 112, 114, 116, 119, 120, 122, 123, 124, 125, 126, 127]
  rows := [
    ⟨7,26,false,23⟩,
    ⟨28,38,false,23⟩,
    ⟨35,52,false,4⟩,
    ⟨35,56,false,19⟩,
    ⟨37,58,true,1⟩,
    ⟨37,60,false,19⟩,
    ⟨37,108,false,2⟩,
    ⟨37,124,true,1⟩,
    ⟨39,42,false,7⟩,
    ⟨39,52,false,12⟩,
    ⟨42,52,false,6⟩,
    ⟨42,99,false,10⟩,
    ⟨44,58,false,18⟩,
    ⟨44,70,false,5⟩,
    ⟨50,70,false,4⟩,
    ⟨50,116,false,19⟩,
    ⟨52,98,false,1⟩,
    ⟨56,97,false,4⟩,
    ⟨67,88,false,23⟩,
    ⟨69,104,false,23⟩,
    ⟨70,90,false,14⟩,
    ⟨71,76,false,19⟩,
    ⟨74,100,false,23⟩,
    ⟨76,98,false,4⟩,
    ⟨82,92,false,19⟩,
    ⟨82,99,false,4⟩,
    ⟨84,90,false,5⟩,
    ⟨84,98,false,18⟩,
    ⟨97,120,false,19⟩,
    ⟨99,112,false,4⟩,
    ⟨99,122,true,1⟩,
    ⟨101,112,false,19⟩,
    ⟨102,106,false,1⟩,
    ⟨102,114,false,18⟩,
    ⟨106,108,false,17⟩,
    ⟨106,103,true,1⟩,
    ⟨114,103,true,1⟩,
    ⟨103,122,true,9⟩,
    ⟨122,124,true,1⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert29
end UnionClosedBoundary.FiniteMask
