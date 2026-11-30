import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey32 : TriFiveProfile := ⟨0,1,1,3⟩
def triFiveCert32 : TriFiveCertified triFiveKey32 where
  xs := [21, 26, 28, 37, 42, 44, 49, 50, 52, 53, 56, 58, 60, 63, 69, 74, 76, 81, 82, 84, 85, 88, 90, 92, 95, 97, 98, 100, 101, 104, 106, 108, 112, 113, 114, 116, 117, 119, 120, 122, 123, 124, 125, 126, 127]
  rows := [
    ⟨21,88,false,22⟩,
    ⟨21,92,false,1⟩,
    ⟨26,52,false,1⟩,
    ⟨26,76,false,22⟩,
    ⟨28,82,false,22⟩,
    ⟨28,85,false,1⟩,
    ⟨37,42,false,2⟩,
    ⟨37,58,true,1⟩,
    ⟨37,60,false,19⟩,
    ⟨37,76,false,1⟩,
    ⟨42,100,false,21⟩,
    ⟨44,49,false,23⟩,
    ⟨50,81,false,17⟩,
    ⟨50,84,false,5⟩,
    ⟨50,97,false,1⟩,
    ⟨52,58,false,18⟩,
    ⟨52,98,false,4⟩,
    ⟨53,56,false,19⟩,
    ⟨56,81,false,4⟩,
    ⟨69,74,false,22⟩,
    ⟨69,90,true,1⟩,
    ⟨74,97,false,1⟩,
    ⟨81,104,false,2⟩,
    ⟨82,117,true,1⟩,
    ⟨84,90,false,18⟩,
    ⟨85,92,false,18⟩,
    ⟨88,97,false,1⟩,
    ⟨97,120,false,19⟩,
    ⟨97,122,true,1⟩,
    ⟨98,113,false,17⟩,
    ⟨98,116,false,2⟩,
    ⟨100,114,false,2⟩,
    ⟨101,104,false,19⟩,
    ⟨104,113,false,2⟩,
    ⟨106,108,false,19⟩,
    ⟨114,116,false,17⟩,
    ⟨117,122,true,9⟩,
    ⟨117,124,true,1⟩,
    ⟨122,124,true,1⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert32
end UnionClosedBoundary.FiniteMask
