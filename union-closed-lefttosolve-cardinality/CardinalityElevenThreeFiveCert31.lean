import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey31 : TriFiveProfile := ⟨0,0,1,3⟩
def triFiveCert31 : TriFiveCertified triFiveKey31 where
  xs := [35, 52, 56, 67, 84, 88, 97, 98, 99, 100, 104, 112, 116, 119, 120, 123, 131, 148, 152, 161, 162, 163, 164, 168, 176, 180, 183, 184, 187, 193, 194, 195, 196, 200, 208, 212, 215, 216, 219, 224, 225, 226, 227, 228, 231, 232, 235, 240, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252]
  rows := [
    ⟨35,52,false,1⟩,
    ⟨35,100,false,6⟩,
    ⟨35,116,true,1⟩,
    ⟨35,164,false,14⟩,
    ⟨35,184,true,1⟩,
    ⟨52,88,false,22⟩,
    ⟨56,84,false,23⟩,
    ⟨67,104,false,23⟩,
    ⟨88,99,true,1⟩,
    ⟨97,116,false,12⟩,
    ⟨97,120,false,12⟩,
    ⟨98,120,false,1⟩,
    ⟨98,168,false,22⟩,
    ⟨99,112,false,18⟩,
    ⟨100,161,false,17⟩,
    ⟨112,225,false,4⟩,
    ⟨112,227,true,1⟩,
    ⟨116,120,false,6⟩,
    ⟨131,208,false,23⟩,
    ⟨148,163,true,1⟩,
    ⟨148,194,false,21⟩,
    ⟨148,195,true,1⟩,
    ⟨152,196,false,23⟩,
    ⟨161,180,false,6⟩,
    ⟨162,180,false,13⟩,
    ⟨162,184,false,10⟩,
    ⟨163,164,false,1⟩,
    ⟨163,176,false,17⟩,
    ⟨164,184,false,8⟩,
    ⟨168,227,true,1⟩,
    ⟨176,225,false,6⟩,
    ⟨193,212,false,12⟩,
    ⟨193,216,false,10⟩,
    ⟨193,244,true,1⟩,
    ⟨194,216,false,1⟩,
    ⟨194,244,true,1⟩,
    ⟨195,200,false,17⟩,
    ⟨195,216,true,1⟩,
    ⟨200,226,false,6⟩,
    ⟨212,216,false,7⟩,
    ⟨225,240,false,8⟩,
    ⟨225,248,true,1⟩,
    ⟨226,232,false,1⟩,
    ⟨226,240,false,11⟩,
    ⟨226,248,true,1⟩,
    ⟨228,232,false,18⟩,
    ⟨228,227,true,1⟩,
    ⟨227,244,true,9⟩,
    ⟨227,248,true,9⟩,
    ⟨244,248,true,1⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert31
end UnionClosedBoundary.FiniteMask
