import CardinalityEightThreeSevenQuarticOut0
import CardinalityEightThreeSevenQuarticOut1
import CardinalityEightThreeSevenQuarticOut2
import CardinalityEightThreeSevenQuarticOut3
import CardinalityEightThreeSevenQuarticOut4
import CardinalityEightThreeSevenQuarticOut5
import CardinalityEightThreeSevenQuarticOut6

namespace UnionClosedBoundary.EightThreeSeven
open Finset EightOneSeven EightTwoSeven

theorem rooted_out_bound (s : ℕ) (hs : s ∈ sixMasks) (a : ℕ) (ha : a ∈ board3 s) (ho : a ||| s ≠ s) :
    pairCapacity (good3 s) 256 (around s a) ≤ 14 := by
  have dec : ∀ s ∈ sixMasks, 63 ≤ s ∧ s < 256 := by decide +kernel
  obtain ⟨hl,hu⟩ := dec s hs
  by_cases h0 : s < 123
  · exact rooted_out_0 s hs (by omega) h0 a ha ho
  by_cases h1 : s < 175
  · exact rooted_out_1 s hs (by omega) h1 a ha ho
  by_cases h2 : s < 190
  · exact rooted_out_2 s hs (by omega) h2 a ha ho
  by_cases h3 : s < 221
  · exact rooted_out_3 s hs (by omega) h3 a ha ho
  by_cases h4 : s < 237
  · exact rooted_out_4 s hs (by omega) h4 a ha ho
  by_cases h5 : s < 246
  · exact rooted_out_5 s hs (by omega) h5 a ha ho
  exact rooted_out_6 s hs (by omega) hu a ha ho

#print axioms rooted_out_bound
end UnionClosedBoundary.EightThreeSeven
