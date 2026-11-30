import CardinalityElevenThreeFiveFixed0Data

namespace UnionClosedBoundary.FiniteMask
set_option maxRecDepth 48000
set_option maxHeartbeats 14000000
private def triFixedVars0_1 : List ℕ := [7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 416, 447, 448, 479, 672, 703, 704, 735, 800, 831, 832, 863, 896, 927, 928, 960, 1184, 1215, 1216, 1247, 1312, 1343, 1344, 1375, 1408, 1439, 1440, 1472, 1568, 1599, 1600, 1631, 1664, 1695, 1696, 1728, 1792, 1823, 1824, 1856, 1920, 1952, 1984, 2003, 2005, 2006, 2009, 2010, 2012]
private def triFixedRows0_1 : List TriRow := [
  ⟨19,1984,true,23⟩,
  ⟨21,1984,true,23⟩,
  ⟨22,1984,true,23⟩,
  ⟨25,1984,true,23⟩,
  ⟨26,1984,true,23⟩,
  ⟨28,1984,true,23⟩,
  ⟨416,31,true,23⟩,
  ⟨448,31,true,23⟩,
  ⟨672,31,true,23⟩,
  ⟨704,31,true,23⟩,
  ⟨800,31,true,23⟩,
  ⟨832,31,true,23⟩,
  ⟨896,31,true,23⟩,
  ⟨1184,31,true,23⟩,
  ⟨1216,31,true,23⟩,
  ⟨1312,31,true,23⟩,
  ⟨1344,31,true,23⟩,
  ⟨1408,31,true,23⟩,
  ⟨1568,31,true,23⟩,
  ⟨1600,31,true,23⟩,
  ⟨1664,31,true,23⟩,
  ⟨1792,31,true,23⟩
]
def triFixedProof0_1 : TriFixedProof triFixedMasks0 [] :=
  .leaf triFixedVars0_1 triFixedRows0_1 1 (by
    refine ⟨by decide,by decide,?_,by decide +kernel,by decide +kernel⟩
    intro x h hx
    exact (by decide : ∀ a∈triFixedLow0, a∈triFixedVars0_1) _ (triFixedLowCover0 _ h hx))
#print axioms triFixedProof0_1
end UnionClosedBoundary.FiniteMask
