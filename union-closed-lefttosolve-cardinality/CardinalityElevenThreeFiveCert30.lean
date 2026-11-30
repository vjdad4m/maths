import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey30 : TriFiveProfile := ⟨0,0,0,3⟩
def triFiveCert30 : TriFiveCertified triFiveKey30 where
  xs := [67, 76, 112, 131, 140, 176, 193, 194, 195, 196, 200, 204, 207, 208, 224, 240, 259, 268, 304, 321, 322, 323, 324, 328, 332, 335, 336, 352, 368, 371, 380, 385, 386, 387, 388, 392, 396, 399, 400, 416, 432, 435, 444, 448, 449, 450, 451, 452, 455, 456, 459, 460, 461, 462, 463, 464, 467, 476, 480, 483, 492, 496, 497, 498, 499, 500, 504, 508]
  rows := [
    ⟨67,76,false,45⟩,
    ⟨67,204,true,1⟩,
    ⟨76,195,true,1⟩,
    ⟨112,200,false,2⟩,
    ⟨112,321,false,42⟩,
    ⟨112,332,true,2⟩,
    ⟨131,140,false,44⟩,
    ⟨131,268,true,2⟩,
    ⟨140,432,true,2⟩,
    ⟨176,388,false,46⟩,
    ⟨193,204,false,2⟩,
    ⟨193,324,false,44⟩,
    ⟨194,204,false,35⟩,
    ⟨194,464,false,11⟩,
    ⟨195,200,false,5⟩,
    ⟨195,208,false,32⟩,
    ⟨196,416,false,46⟩,
    ⟨200,240,false,38⟩,
    ⟨200,321,false,2⟩,
    ⟨208,385,false,10⟩,
    ⟨208,451,true,2⟩,
    ⟨208,460,true,2⟩,
    ⟨224,385,false,34⟩,
    ⟨224,386,false,8⟩,
    ⟨224,449,false,2⟩,
    ⟨224,451,true,2⟩,
    ⟨259,336,false,46⟩,
    ⟨268,304,false,40⟩,
    ⟨268,322,false,4⟩,
    ⟨304,322,false,6⟩,
    ⟨321,460,true,2⟩,
    ⟨322,332,false,12⟩,
    ⟨322,400,false,22⟩,
    ⟨322,496,true,2⟩,
    ⟨323,328,false,10⟩,
    ⟨323,332,true,2⟩,
    ⟨323,352,false,24⟩,
    ⟨323,368,true,2⟩,
    ⟨324,496,true,2⟩,
    ⟨328,368,false,36⟩,
    ⟨332,352,false,22⟩,
    ⟨385,496,true,2⟩,
    ⟨386,396,false,38⟩,
    ⟨387,392,false,12⟩,
    ⟨387,400,false,24⟩,
    ⟨387,432,true,2⟩,
    ⟨392,432,false,34⟩,
    ⟨449,452,false,36⟩,
    ⟨450,456,false,4⟩,
    ⟨450,480,false,32⟩,
    ⟨450,460,true,2⟩,
    ⟨452,451,true,2⟩,
    ⟨456,464,false,27⟩,
    ⟨456,480,false,4⟩,
    ⟨456,451,true,2⟩,
    ⟨456,496,true,2⟩,
    ⟨480,460,true,2⟩,
    ⟨451,460,true,18⟩,
    ⟨451,496,true,18⟩,
    ⟨460,496,true,18⟩]
  scale := 2
  verified := by decide +kernel

#print axioms triFiveCert30
end UnionClosedBoundary.FiniteMask
