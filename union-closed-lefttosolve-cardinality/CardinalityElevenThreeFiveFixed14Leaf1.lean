import CardinalityElevenThreeFiveFixed14Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars14_1 : List ℕ := [7, 56, 259, 261, 262, 263, 448, 536, 552, 560, 568, 704, 832, 896, 960, 1016, 1027, 1029, 1030, 1031, 1048, 1064, 1072, 1080, 1216, 1281, 1282, 1283, 1284, 1285, 1286, 1287, 1311, 1327, 1335, 1343, 1344, 1408, 1472, 1479, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1595, 1597, 1598, 1599, 1600, 1664, 1728, 1735, 1784, 1792, 1807, 1815, 1823, 1831, 1839, 1847, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1863, 1912, 1920, 1976, 1984, 1989, 1990, 1991, 2008, 2024, 2032, 2040]
private def triFixedRows14_1 : List TriRow := [
  ⟨7,1592,true,23⟩,
  ⟨56,1287,true,20⟩,
  ⟨261,1592,true,23⟩,
  ⟨262,448,false,16⟩,
  ⟨536,1664,false,18⟩,
  ⟨552,704,false,12⟩,
  ⟨552,1287,true,10⟩,
  ⟨560,1984,true,9⟩,
  ⟨568,960,true,9⟩,
  ⟨704,1592,true,9⟩,
  ⟨832,1544,false,9⟩,
  ⟨832,1592,true,9⟩,
  ⟨896,1284,false,13⟩,
  ⟨1027,1408,false,13⟩,
  ⟨1027,1592,true,9⟩,
  ⟨1029,1592,true,9⟩,
  ⟨1030,1592,true,9⟩,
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
  ⟨1592,1984,true,23⟩
]
def triFixedProof14_1 : TriFixedProof triFixedMasks14 [] :=
  .leaf triFixedVars14_1 triFixedRows14_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow14, a∈triFixedVars14_1) _ (triFixedLowCover14 _ h hx))
#print axioms triFixedProof14_1
end UnionClosedBoundary.FiniteMask
