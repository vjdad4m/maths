import CardinalityElevenThreeFiveFixed5Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars5_1 : List ℕ := [7, 131, 133, 134, 135, 152, 259, 261, 262, 263, 352, 385, 386, 387, 388, 389, 390, 391, 536, 608, 648, 656, 664, 800, 832, 864, 927, 999, 1048, 1120, 1160, 1168, 1176, 1312, 1344, 1376, 1423, 1431, 1439, 1447, 1479, 1511, 1544, 1552, 1560, 1568, 1600, 1632, 1664, 1672, 1680, 1688, 1695, 1792, 1823, 1824, 1856, 1888, 1895, 1912, 1927, 1935, 1943, 1947, 1949, 1950, 1951, 1959, 1976, 1991, 2008, 2019, 2021, 2022, 2023, 2024, 2032, 2040]
private def triFixedRows5_1 : List TriRow := [
  ⟨7,1888,true,19⟩,
  ⟨131,1888,true,14⟩,
  ⟨133,1888,true,14⟩,
  ⟨134,1888,true,14⟩,
  ⟨135,1688,true,19⟩,
  ⟨259,1688,true,13⟩,
  ⟨261,1688,true,14⟩,
  ⟨262,1688,true,13⟩,
  ⟨263,1560,true,15⟩,
  ⟨387,1688,true,10⟩,
  ⟨390,1688,true,10⟩,
  ⟨536,1600,false,15⟩,
  ⟨608,391,true,14⟩,
  ⟨664,391,true,16⟩,
  ⟨832,1664,false,11⟩,
  ⟨1048,391,true,12⟩,
  ⟨1048,1888,true,9⟩,
  ⟨1120,1552,false,17⟩,
  ⟨1160,391,true,9⟩,
  ⟨1168,391,true,9⟩,
  ⟨1168,1888,true,9⟩,
  ⟨1176,391,true,11⟩,
  ⟨1312,1664,false,11⟩,
  ⟨1312,391,true,9⟩,
  ⟨1344,391,true,9⟩,
  ⟨1344,1688,true,9⟩,
  ⟨1376,391,true,17⟩,
  ⟨1544,1632,false,9⟩,
  ⟨1544,391,true,13⟩,
  ⟨1568,391,true,18⟩,
  ⟨1672,391,true,10⟩,
  ⟨1672,1888,true,9⟩,
  ⟨1680,391,true,19⟩,
  ⟨1792,391,true,9⟩,
  ⟨1824,1688,true,9⟩,
  ⟨1856,391,true,19⟩,
  ⟨391,1688,true,61⟩,
  ⟨391,1888,true,61⟩,
  ⟨1688,1888,true,23⟩
]
def triFixedProof5_1 : TriFixedProof triFixedMasks5 [] :=
  .leaf triFixedVars5_1 triFixedRows5_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow5, a∈triFixedVars5_1) _ (triFixedLowCover5 _ h hx))
#print axioms triFixedProof5_1
end UnionClosedBoundary.FiniteMask
