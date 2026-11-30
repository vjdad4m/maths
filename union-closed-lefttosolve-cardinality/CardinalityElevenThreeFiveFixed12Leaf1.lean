import CardinalityElevenThreeFiveFixed12Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars12_1 : List ℕ := [7, 11, 13, 14, 15, 304, 448, 560, 704, 784, 800, 816, 832, 896, 960, 1027, 1029, 1030, 1031, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1072, 1216, 1296, 1312, 1328, 1343, 1344, 1408, 1472, 1487, 1552, 1568, 1583, 1584, 1599, 1600, 1615, 1664, 1679, 1728, 1743, 1792, 1807, 1808, 1823, 1824, 1839, 1840, 1847, 1851, 1853, 1854, 1855, 1856, 1871, 1920, 1935, 1984, 1991, 1995, 1997, 1998, 1999, 2032]
private def triFixedRows12_1 : List TriRow := [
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
  ⟨1344,1552,false,10⟩,
  ⟨1568,1920,false,10⟩,
  ⟨1568,1039,true,9⟩,
  ⟨1584,1039,true,16⟩,
  ⟨1600,1039,true,9⟩,
  ⟨1664,1039,true,9⟩,
  ⟨1728,1039,true,19⟩,
  ⟨1792,1039,true,9⟩,
  ⟨1808,1039,true,19⟩,
  ⟨1824,1039,true,18⟩,
  ⟨1856,1039,true,18⟩,
  ⟨1920,1039,true,9⟩,
  ⟨1039,1840,true,61⟩,
  ⟨1039,1984,true,61⟩,
  ⟨1840,1984,true,9⟩
]
def triFixedProof12_1 : TriFixedProof triFixedMasks12 [] :=
  .leaf triFixedVars12_1 triFixedRows12_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow12, a∈triFixedVars12_1) _ (triFixedLowCover12 _ h hx))
#print axioms triFixedProof12_1
end UnionClosedBoundary.FiniteMask
