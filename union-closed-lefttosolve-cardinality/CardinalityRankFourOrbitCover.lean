import CardinalityRankFourOrbitCover0
import CardinalityRankFourOrbitCover1
import CardinalityRankFourOrbitCover2
import CardinalityRankFourOrbitCover3
import CardinalityRankFourOrbitCover4
import CardinalityRankFourOrbitCover5
import CardinalityRankFourOrbitCover6
import CardinalityRankFourOrbitCover7
import CardinalityRankFourOrbitCover8
import CardinalityRankFourOrbitCover9
import CardinalityRankFourOrbitCover10
import CardinalityRankFourOrbitCover11
import CardinalityRankFourOrbitCover12
import CardinalityRankFourOrbitCover13
import CardinalityRankFourOrbitCover14
import CardinalityRankFourOrbitCover15

namespace UnionClosedBoundary
open Finset

theorem rankFourCoveredCode (a : ℕ) (bound : a<32768) (c : (decodeSubset 15 a).card=8) :
    ∃ w,RankFourCoverMatch a w := by
  let b := a/128
  let r := a%128
  have rel : 128*b+r=a := by dsimp [b,r]; omega
  have rb : r∈range 128 := mem_range.mpr (Nat.mod_lt _ (by decide))
  have bb : b<256 := by dsimp [b]; omega
  rw [←rel] at c ⊢
  by_cases h0 : b<16
  · exact rankFourCoveredGroup0 b r (by omega) h0 rb c
  by_cases h1 : b<32
  · exact rankFourCoveredGroup1 b r (by omega) h1 rb c
  by_cases h2 : b<48
  · exact rankFourCoveredGroup2 b r (by omega) h2 rb c
  by_cases h3 : b<64
  · exact rankFourCoveredGroup3 b r (by omega) h3 rb c
  by_cases h4 : b<80
  · exact rankFourCoveredGroup4 b r (by omega) h4 rb c
  by_cases h5 : b<96
  · exact rankFourCoveredGroup5 b r (by omega) h5 rb c
  by_cases h6 : b<112
  · exact rankFourCoveredGroup6 b r (by omega) h6 rb c
  by_cases h7 : b<128
  · exact rankFourCoveredGroup7 b r (by omega) h7 rb c
  by_cases h8 : b<144
  · exact rankFourCoveredGroup8 b r (by omega) h8 rb c
  by_cases h9 : b<160
  · exact rankFourCoveredGroup9 b r (by omega) h9 rb c
  by_cases h10 : b<176
  · exact rankFourCoveredGroup10 b r (by omega) h10 rb c
  by_cases h11 : b<192
  · exact rankFourCoveredGroup11 b r (by omega) h11 rb c
  by_cases h12 : b<208
  · exact rankFourCoveredGroup12 b r (by omega) h12 rb c
  by_cases h13 : b<224
  · exact rankFourCoveredGroup13 b r (by omega) h13 rb c
  by_cases h14 : b<240
  · exact rankFourCoveredGroup14 b r (by omega) h14 rb c
  exact rankFourCoveredGroup15 b r (by omega) bb rb c

#print axioms rankFourCoveredCode
end UnionClosedBoundary
