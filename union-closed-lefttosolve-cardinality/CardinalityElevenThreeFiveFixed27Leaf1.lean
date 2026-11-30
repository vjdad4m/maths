import CardinalityElevenThreeFiveFixed27Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars27_1 : List ℕ := [11, 52, 56, 67, 73, 74, 75, 84, 88, 100, 104, 112, 116, 120, 127, 131, 137, 138, 139, 148, 152, 164, 168, 176, 180, 184, 187, 191, 193, 194, 195, 196, 200, 201, 202, 203, 207, 208, 212, 216, 223, 224, 228, 231, 232, 235, 238, 239, 240, 244, 246, 247, 248, 249, 251, 252, 253, 254, 255]
private def triFixedRows27_1 : List TriRow := [
  ⟨11,116,true,9⟩,
  ⟨11,180,true,9⟩,
  ⟨52,120,false,19⟩,
  ⟨56,73,false,14⟩,
  ⟨56,180,false,9⟩,
  ⟨67,88,false,18⟩,
  ⟨67,112,false,4⟩,
  ⟨73,244,true,9⟩,
  ⟨74,112,false,10⟩,
  ⟨74,196,false,12⟩,
  ⟨75,104,false,18⟩,
  ⟨84,152,false,22⟩,
  ⟨88,116,false,4⟩,
  ⟨100,232,false,13⟩,
  ⟨100,203,true,9⟩,
  ⟨104,116,false,5⟩,
  ⟨112,193,false,8⟩,
  ⟨131,148,false,23⟩,
  ⟨137,208,false,22⟩,
  ⟨138,176,false,14⟩,
  ⟨138,244,true,8⟩,
  ⟨139,152,false,1⟩,
  ⟨139,168,false,17⟩,
  ⟨139,176,true,1⟩,
  ⟨164,184,false,19⟩,
  ⟨164,195,true,1⟩,
  ⟨164,200,false,2⟩,
  ⟨168,180,false,1⟩,
  ⟨168,193,false,3⟩,
  ⟨176,193,false,8⟩,
  ⟨193,240,false,4⟩,
  ⟨194,212,false,7⟩,
  ⟨194,240,false,15⟩,
  ⟨194,244,true,1⟩,
  ⟨195,196,false,3⟩,
  ⟨195,224,false,5⟩,
  ⟨195,244,true,9⟩,
  ⟨196,216,false,2⟩,
  ⟨196,232,false,5⟩,
  ⟨196,203,true,1⟩,
  ⟨200,212,false,3⟩,
  ⟨200,228,false,18⟩,
  ⟨201,224,false,18⟩,
  ⟨201,248,true,1⟩,
  ⟨202,208,false,1⟩,
  ⟨202,216,false,16⟩,
  ⟨202,228,true,1⟩,
  ⟨212,203,true,9⟩,
  ⟨232,203,true,1⟩,
  ⟨203,244,true,23⟩,
  ⟨203,248,true,9⟩,
  ⟨244,248,true,1⟩
]
def triFixedProof27_1 : TriFixedProof triFixedMasks27 [] :=
  .leaf triFixedVars27_1 triFixedRows27_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow27, a∈triFixedVars27_1) _ (triFixedLowCover27 _ h hx))
#print axioms triFixedProof27_1
end UnionClosedBoundary.FiniteMask
