import CardinalityElevenThreeFiveFixed1Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars1_1 : List ℕ := [7, 11, 13, 14, 15, 131, 133, 134, 135, 137, 138, 139, 140, 141, 142, 143, 304, 447, 448, 560, 703, 704, 784, 800, 816, 832, 896, 927, 943, 960, 975, 1072, 1215, 1216, 1296, 1312, 1328, 1344, 1408, 1439, 1455, 1472, 1487, 1552, 1568, 1584, 1600, 1664, 1695, 1711, 1728, 1743, 1792, 1808, 1824, 1840, 1847, 1851, 1853, 1854, 1856, 1920, 1935, 1971, 1973, 1974, 1977, 1978, 1980, 1984, 1999]
private def triFixedRows1_1 : List TriRow := [
  ⟨7,1840,true,23⟩,
  ⟨11,1840,true,23⟩,
  ⟨13,1840,true,23⟩,
  ⟨14,1840,true,23⟩,
  ⟨131,1840,true,23⟩,
  ⟨133,1840,true,23⟩,
  ⟨134,1840,true,23⟩,
  ⟨137,1840,true,23⟩,
  ⟨138,1840,true,23⟩,
  ⟨140,1840,true,23⟩,
  ⟨304,143,true,23⟩,
  ⟨560,143,true,23⟩,
  ⟨784,143,true,23⟩,
  ⟨800,143,true,23⟩,
  ⟨832,143,true,23⟩,
  ⟨1072,143,true,23⟩,
  ⟨1296,143,true,23⟩,
  ⟨1312,143,true,23⟩,
  ⟨1344,143,true,23⟩,
  ⟨1552,143,true,23⟩,
  ⟨1568,143,true,23⟩,
  ⟨1600,143,true,23⟩,
  ⟨1792,143,true,23⟩,
  ⟨143,1984,true,61⟩
]
def triFixedProof1_1 : TriFixedProof triFixedMasks1 [] :=
  .leaf triFixedVars1_1 triFixedRows1_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow1, a∈triFixedVars1_1) _ (triFixedLowCover1 _ h hx))
#print axioms triFixedProof1_1
end UnionClosedBoundary.FiniteMask
