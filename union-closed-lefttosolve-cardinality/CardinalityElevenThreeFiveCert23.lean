import CardinalityElevenThreeFiveCertified

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 42000
set_option maxHeartbeats 13000000
def triFiveKey23 : TriFiveProfile := ⟨0,0,0,2⟩
def triFiveCert23 : TriFiveCertified triFiveKey23 where
  xs := [7, 56, 448, 515, 517, 518, 519, 536, 552, 560, 568, 575, 704, 832, 896, 960, 967, 1016, 1027, 1029, 1030, 1031, 1048, 1064, 1072, 1080, 1087, 1216, 1344, 1408, 1472, 1479, 1528, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1552, 1560, 1567, 1568, 1576, 1583, 1584, 1591, 1592, 1595, 1597, 1598, 1599, 1600, 1664, 1728, 1735, 1784, 1792, 1856, 1863, 1912, 1920, 1927, 1976, 1984, 1987, 1989, 1990, 1991, 2008, 2024, 2032, 2040]
  rows := [
    ⟨7,960,true,5⟩,
    ⟨7,1080,true,9⟩,
    ⟨56,519,true,7⟩,
    ⟨56,1472,true,9⟩,
    ⟨448,568,true,6⟩,
    ⟨448,1031,true,9⟩,
    ⟨515,1792,false,17⟩,
    ⟨517,536,false,15⟩,
    ⟨518,560,false,6⟩,
    ⟨518,704,false,5⟩,
    ⟨518,1592,true,9⟩,
    ⟨519,960,true,4⟩,
    ⟨536,1540,false,4⟩,
    ⟨552,896,false,11⟩,
    ⟨552,1984,true,9⟩,
    ⟨560,704,false,15⟩,
    ⟨568,1728,true,5⟩,
    ⟨832,1544,false,12⟩,
    ⟨832,1592,true,9⟩,
    ⟨896,1543,true,9⟩,
    ⟨1027,1048,false,19⟩,
    ⟨1029,1408,false,10⟩,
    ⟨1029,1568,false,3⟩,
    ⟨1029,1664,false,8⟩,
    ⟨1030,1568,false,10⟩,
    ⟨1030,1984,true,9⟩,
    ⟨1031,1856,true,9⟩,
    ⟨1064,1664,false,12⟩,
    ⟨1064,1543,true,9⟩,
    ⟨1072,1543,true,9⟩,
    ⟨1072,1984,true,7⟩,
    ⟨1216,1538,false,20⟩,
    ⟨1344,1552,false,20⟩,
    ⟨1408,1592,true,8⟩,
    ⟨1472,1560,true,4⟩,
    ⟨1537,1584,false,13⟩,
    ⟨1537,1856,false,8⟩,
    ⟨1539,1592,true,9⟩,
    ⟨1539,1984,true,7⟩,
    ⟨1540,1920,false,17⟩,
    ⟨1541,1592,true,6⟩,
    ⟨1541,1984,true,9⟩,
    ⟨1542,1544,false,9⟩,
    ⟨1542,1568,false,8⟩,
    ⟨1560,1543,true,7⟩,
    ⟨1560,1984,true,4⟩,
    ⟨1576,1600,false,18⟩,
    ⟨1584,1600,false,3⟩,
    ⟨1728,1543,true,9⟩,
    ⟨1728,1592,true,3⟩,
    ⟨1543,1592,true,23⟩,
    ⟨1543,1984,true,23⟩,
    ⟨1592,1984,true,23⟩]
  scale := 1
  verified := by decide +kernel

#print axioms triFiveCert23
end UnionClosedBoundary.FiniteMask
