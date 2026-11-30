import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey12 : TriFiveProfile := ⟨0,0,2,1⟩
def triFiveCert12 : TriFiveCertified triFiveKey12 where
  xs := [7, 11, 13, 14, 15, 304, 448, 560, 704, 784, 800, 816, 832, 896, 960, 1027, 1029, 1030, 1031, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1072, 1216, 1296, 1312, 1328, 1343, 1344, 1408, 1472, 1487, 1552, 1568, 1584, 1599, 1600, 1664, 1728, 1743, 1792, 1808, 1823, 1824, 1839, 1840, 1847, 1851, 1853, 1854, 1855, 1856, 1871, 1920, 1935, 1984, 1991, 1995, 1997, 1998, 1999]
  rows := [
    ⟨7,1840,true,23⟩,
    ⟨11,1984,true,19⟩,
    ⟨13,1840,true,23⟩,
    ⟨14,1984,true,19⟩,
    ⟨304,1039,true,22⟩,
    ⟨448,1039,true,23⟩,
    ⟨704,784,false,17⟩,
    ⟨800,960,false,16⟩,
    ⟨816,832,false,16⟩,
    ⟨896,1039,true,14⟩,
    ⟨1031,1984,true,19⟩,
    ⟨1035,1840,true,19⟩,
    ⟨1037,1984,true,19⟩,
    ⟨1038,1840,true,19⟩,
    ⟨1312,1472,false,14⟩,
    ⟨1328,1408,false,12⟩,
    ⟨1568,1920,false,10⟩,
    ⟨1584,1039,true,16⟩,
    ⟨1728,1039,true,19⟩,
    ⟨1808,1039,true,19⟩,
    ⟨1824,1039,true,18⟩,
    ⟨1856,1039,true,18⟩,
    ⟨1039,1840,true,61⟩,
    ⟨1039,1984,true,61⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert12
end UnionClosedBoundary.FiniteMask
