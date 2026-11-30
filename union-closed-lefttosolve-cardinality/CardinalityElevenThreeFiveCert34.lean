import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey34 : TriFiveProfile := ⟨0,0,0,4⟩
def triFiveCert34 : TriFiveCertified triFiveKey34 where
  xs := [25, 26, 28, 41, 42, 44, 49, 50, 52, 56, 57, 58, 60, 73, 74, 76, 81, 82, 84, 88, 89, 90, 92, 97, 98, 100, 104, 105, 106, 108, 112, 113, 114, 116, 120, 121, 122, 123, 124, 125, 126]
  rows := [
    ⟨25,44,false,19⟩,
    ⟨25,58,false,4⟩,
    ⟨26,60,false,4⟩,
    ⟨26,84,false,12⟩,
    ⟨26,89,false,8⟩,
    ⟨28,41,false,4⟩,
    ⟨28,73,false,12⟩,
    ⟨28,90,false,8⟩,
    ⟨41,108,false,19⟩,
    ⟨42,97,false,23⟩,
    ⟨44,49,false,4⟩,
    ⟨49,114,false,19⟩,
    ⟨50,57,false,19⟩,
    ⟨50,116,false,4⟩,
    ⟨52,82,false,23⟩,
    ⟨58,60,false,15⟩,
    ⟨73,90,false,12⟩,
    ⟨74,92,false,19⟩,
    ⟨74,105,false,4⟩,
    ⟨76,81,false,12⟩,
    ⟨76,105,false,11⟩,
    ⟨81,116,false,11⟩,
    ⟨84,89,false,12⟩,
    ⟨98,113,false,19⟩,
    ⟨98,116,false,4⟩,
    ⟨100,105,false,4⟩,
    ⟨100,106,false,19⟩,
    ⟨121,122,true,1⟩,
    ⟨121,124,true,1⟩,
    ⟨122,124,true,1⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert34
end UnionClosedBoundary.FiniteMask
