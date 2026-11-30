import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey28 : TriFiveProfile := ⟨1,1,1,2⟩
def triFiveCert28 : TriFiveCertified triFiveKey28 where
  xs := [25, 42, 52, 73, 74, 81, 84, 88, 89, 98, 100, 104, 106, 112, 116, 123, 126, 137, 138, 145, 148, 152, 153, 162, 164, 168, 170, 176, 180, 187, 189, 193, 194, 196, 200, 201, 202, 208, 209, 212, 216, 217, 219, 221, 224, 226, 228, 232, 234, 235, 237, 238, 240, 244, 245, 246, 249, 250, 251, 252, 253, 254]
  rows := [
    ⟨25,42,false,23⟩,
    ⟨52,74,true,1⟩,
    ⟨52,104,false,21⟩,
    ⟨52,153,true,1⟩,
    ⟨73,106,false,2⟩,
    ⟨73,224,false,20⟩,
    ⟨74,112,false,21⟩,
    ⟨74,217,true,1⟩,
    ⟨81,98,false,14⟩,
    ⟨81,106,true,1⟩,
    ⟨81,116,false,8⟩,
    ⟨84,89,false,19⟩,
    ⟨84,200,false,4⟩,
    ⟨88,194,false,23⟩,
    ⟨98,116,false,9⟩,
    ⟨100,106,false,14⟩,
    ⟨100,137,true,1⟩,
    ⟨100,232,false,8⟩,
    ⟨104,116,false,2⟩,
    ⟨106,112,false,2⟩,
    ⟨137,148,false,22⟩,
    ⟨138,148,false,1⟩,
    ⟨138,153,false,18⟩,
    ⟨138,176,false,4⟩,
    ⟨145,170,true,1⟩,
    ⟨145,196,false,20⟩,
    ⟨145,224,false,2⟩,
    ⟨145,244,true,1⟩,
    ⟨152,180,false,19⟩,
    ⟨152,232,false,4⟩,
    ⟨162,208,false,22⟩,
    ⟨162,244,true,1⟩,
    ⟨164,170,false,18⟩,
    ⟨164,226,false,5⟩,
    ⟨168,193,false,22⟩,
    ⟨168,244,true,1⟩,
    ⟨176,216,false,19⟩,
    ⟨193,234,true,1⟩,
    ⟨196,232,false,2⟩,
    ⟨196,217,true,1⟩,
    ⟨196,234,true,1⟩,
    ⟨200,228,false,19⟩,
    ⟨201,202,false,18⟩,
    ⟨201,224,false,1⟩,
    ⟨202,208,false,1⟩,
    ⟨209,212,false,19⟩,
    ⟨226,240,false,14⟩,
    ⟨232,240,false,4⟩,
    ⟨232,217,true,1⟩,
    ⟨240,234,true,1⟩,
    ⟨217,234,true,9⟩,
    ⟨217,244,true,9⟩,
    ⟨234,244,true,9⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert28
end UnionClosedBoundary.FiniteMask
