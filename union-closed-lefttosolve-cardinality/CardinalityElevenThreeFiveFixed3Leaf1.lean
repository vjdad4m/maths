import CardinalityElevenThreeFiveFixed3Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars3_1 : List ℕ := [7, 56, 131, 133, 134, 135, 259, 261, 262, 263, 385, 386, 387, 388, 389, 390, 391, 447, 448, 536, 552, 560, 568, 704, 832, 896, 927, 943, 951, 959, 960, 1048, 1064, 1072, 1080, 1216, 1344, 1408, 1439, 1455, 1463, 1471, 1472, 1544, 1552, 1560, 1568, 1576, 1584, 1592, 1599, 1600, 1664, 1723, 1725, 1726, 1728, 1792, 1851, 1853, 1854, 1856, 1920, 1935, 1943, 1951, 1959, 1967, 1975, 1977, 1978, 1980, 1984, 1991, 2040]
private def triFixedRows3_1 : List TriRow := [
  ⟨7,1592,true,23⟩,
  ⟨56,391,true,23⟩,
  ⟨131,1592,true,23⟩,
  ⟨133,1592,true,23⟩,
  ⟨134,1592,true,23⟩,
  ⟨259,1592,true,23⟩,
  ⟨261,1592,true,23⟩,
  ⟨262,1592,true,23⟩,
  ⟨385,1592,true,23⟩,
  ⟨386,1592,true,23⟩,
  ⟨388,1592,true,23⟩,
  ⟨536,391,true,23⟩,
  ⟨552,391,true,23⟩,
  ⟨560,391,true,23⟩,
  ⟨568,391,true,61⟩,
  ⟨1048,391,true,23⟩,
  ⟨1064,391,true,23⟩,
  ⟨1072,391,true,23⟩,
  ⟨1080,391,true,61⟩,
  ⟨1544,391,true,23⟩,
  ⟨1552,391,true,23⟩,
  ⟨1560,391,true,61⟩,
  ⟨1568,391,true,23⟩,
  ⟨1576,391,true,61⟩,
  ⟨1584,391,true,61⟩,
  ⟨391,1984,true,23⟩,
  ⟨1592,1984,true,23⟩
]
def triFixedProof3_1 : TriFixedProof triFixedMasks3 [] :=
  .leaf triFixedVars3_1 triFixedRows3_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow3, a∈triFixedVars3_1) _ (triFixedLowCover3 _ h hx))
#print axioms triFixedProof3_1
end UnionClosedBoundary.FiniteMask
