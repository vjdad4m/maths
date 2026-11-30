import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey4 : TriFiveProfile := ⟨0,2,3,0⟩
def triFiveCert4 : TriFiveCertified triFiveKey4 where
  xs := [7, 35, 37, 38, 39, 67, 69, 70, 71, 97, 98, 99, 100, 101, 102, 103, 152, 224, 231, 255, 280, 352, 359, 383, 392, 400, 408, 416, 448, 480, 487, 495, 503, 511, 536, 608, 615, 639, 648, 656, 664, 672, 704, 736, 743, 751, 759, 767, 776, 784, 792, 800, 832, 864, 871, 879, 887, 895, 896, 904, 912, 920, 927, 928, 952, 955, 957, 958, 959, 960, 984, 987, 989, 990, 991, 992, 999, 1007, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022]
  rows := [
    ⟨7,920,true,23⟩,
    ⟨35,920,true,23⟩,
    ⟨37,920,true,23⟩,
    ⟨38,920,true,23⟩,
    ⟨39,920,true,61⟩,
    ⟨67,920,true,23⟩,
    ⟨69,920,true,23⟩,
    ⟨70,920,true,23⟩,
    ⟨71,920,true,61⟩,
    ⟨97,920,true,23⟩,
    ⟨98,920,true,23⟩,
    ⟨99,920,true,61⟩,
    ⟨100,920,true,23⟩,
    ⟨101,920,true,61⟩,
    ⟨102,920,true,61⟩,
    ⟨152,103,true,23⟩,
    ⟨224,103,true,23⟩,
    ⟨280,103,true,23⟩,
    ⟨352,103,true,23⟩,
    ⟨392,103,true,23⟩,
    ⟨400,103,true,23⟩,
    ⟨408,103,true,61⟩,
    ⟨480,103,true,19⟩,
    ⟨536,103,true,23⟩,
    ⟨608,103,true,23⟩,
    ⟨648,103,true,23⟩,
    ⟨656,103,true,23⟩,
    ⟨664,103,true,61⟩,
    ⟨736,103,true,19⟩,
    ⟨776,103,true,23⟩,
    ⟨784,103,true,23⟩,
    ⟨792,103,true,61⟩,
    ⟨864,103,true,19⟩,
    ⟨904,103,true,61⟩,
    ⟨912,103,true,61⟩,
    ⟨928,920,true,19⟩,
    ⟨960,920,true,19⟩,
    ⟨103,992,true,23⟩,
    ⟨920,992,true,9⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert4
end UnionClosedBoundary.FiniteMask
