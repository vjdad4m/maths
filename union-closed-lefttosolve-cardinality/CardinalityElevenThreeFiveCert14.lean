import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey14 : TriFiveProfile := ⟨0,1,1,1⟩
def triFiveCert14 : TriFiveCertified triFiveKey14 where
  xs := [7, 56, 259, 261, 262, 263, 448, 536, 552, 560, 568, 704, 832, 896, 960, 1027, 1029, 1030, 1031, 1048, 1064, 1072, 1080, 1216, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1311, 1327, 1335, 1343, 1344, 1408, 1472, 1479, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1599, 1600, 1664, 1728, 1735, 1792, 1807, 1815, 1823, 1831, 1839, 1847, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1863, 1920, 1976, 1984, 1989, 1990, 1991, 2008, 2024, 2040]
  rows := [
    ⟨7,1592,true,23⟩,
    ⟨56,1287,true,20⟩,
    ⟨261,1592,true,23⟩,
    ⟨262,448,false,16⟩,
    ⟨536,1664,false,18⟩,
    ⟨552,704,false,12⟩,
    ⟨552,1287,true,10⟩,
    ⟨896,1284,false,13⟩,
    ⟨1027,1408,false,13⟩,
    ⟨1030,1984,true,9⟩,
    ⟨1031,1728,true,9⟩,
    ⟨1048,1287,true,9⟩,
    ⟨1048,1984,true,9⟩,
    ⟨1064,1287,true,9⟩,
    ⟨1064,1984,true,9⟩,
    ⟨1072,1216,false,13⟩,
    ⟨1072,1287,true,9⟩,
    ⟨1281,1600,false,9⟩,
    ⟨1281,1592,true,9⟩,
    ⟨1282,1592,true,9⟩,
    ⟨1283,1592,true,19⟩,
    ⟨1284,1592,true,9⟩,
    ⟨1285,1984,true,9⟩,
    ⟨1286,1592,true,19⟩,
    ⟨1472,1287,true,9⟩,
    ⟨1544,1287,true,9⟩,
    ⟨1552,1287,true,9⟩,
    ⟨1560,1287,true,19⟩,
    ⟨1568,1856,false,13⟩,
    ⟨1568,1287,true,9⟩,
    ⟨1576,1287,true,13⟩,
    ⟨1584,1287,true,19⟩,
    ⟨1600,1287,true,9⟩,
    ⟨1920,1592,true,9⟩,
    ⟨1287,1592,true,61⟩,
    ⟨1287,1984,true,23⟩,
    ⟨1592,1984,true,23⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert14
end UnionClosedBoundary.FiniteMask
