import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey2 : TriFiveProfile := ⟨0,1,4,0⟩
def triFiveCert2 : TriFiveCertified triFiveKey2 where
  xs := [7, 11, 13, 14, 15, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 208, 224, 239, 255, 336, 352, 367, 383, 400, 416, 431, 447, 448, 464, 480, 495, 511, 592, 608, 623, 639, 656, 672, 687, 703, 704, 720, 736, 751, 767, 784, 800, 815, 831, 832, 848, 864, 879, 895, 896, 912, 928, 943, 959, 960, 976, 983, 987, 989, 990, 991, 992, 1007, 1008, 1011, 1013, 1014, 1015, 1017, 1018, 1019, 1020, 1021, 1022]
  rows := [
    ⟨7,976,true,23⟩,
    ⟨11,976,true,23⟩,
    ⟨13,976,true,23⟩,
    ⟨14,976,true,23⟩,
    ⟨15,976,true,61⟩,
    ⟨35,976,true,23⟩,
    ⟨37,976,true,23⟩,
    ⟨38,976,true,23⟩,
    ⟨39,976,true,61⟩,
    ⟨41,976,true,23⟩,
    ⟨42,976,true,23⟩,
    ⟨43,976,true,61⟩,
    ⟨44,976,true,23⟩,
    ⟨45,976,true,61⟩,
    ⟨46,976,true,61⟩,
    ⟨208,47,true,23⟩,
    ⟨224,47,true,23⟩,
    ⟨336,47,true,23⟩,
    ⟨352,47,true,23⟩,
    ⟨400,47,true,23⟩,
    ⟨416,47,true,23⟩,
    ⟨448,47,true,23⟩,
    ⟨464,47,true,61⟩,
    ⟨480,47,true,19⟩,
    ⟨592,47,true,23⟩,
    ⟨608,47,true,23⟩,
    ⟨656,47,true,23⟩,
    ⟨672,47,true,23⟩,
    ⟨704,47,true,23⟩,
    ⟨720,47,true,61⟩,
    ⟨736,47,true,19⟩,
    ⟨784,47,true,23⟩,
    ⟨800,47,true,23⟩,
    ⟨832,47,true,23⟩,
    ⟨848,47,true,61⟩,
    ⟨864,47,true,19⟩,
    ⟨896,47,true,23⟩,
    ⟨912,47,true,61⟩,
    ⟨928,47,true,19⟩,
    ⟨47,992,true,61⟩,
    ⟨976,992,true,1⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert2
end UnionClosedBoundary.FiniteMask
