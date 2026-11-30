import CardinalityEightThreeSevenQuartic0
import CardinalityEightThreeSevenQuartic1
import CardinalityEightThreeSevenQuartic2
import CardinalityEightThreeSevenQuartic3
import CardinalityEightThreeSevenQuartic4
import CardinalityEightThreeSevenQuartic5
import CardinalityEightThreeSevenQuartic6

namespace UnionClosedBoundary.EightThreeSeven
open Finset EightOneSeven EightTwoSeven

theorem rooted_bound (s : ℕ) (hs : s ∈ sixMasks) (a : ℕ) (ha : a ∈ board3 s) :
    pairCapacity (good3 s) 256 (around s a) ≤ 19 := by
  have dec : ∀ s ∈ sixMasks, 63 ≤ s ∧ s < 256 := by decide +kernel
  obtain ⟨hl,hu⟩ := dec s hs
  by_cases h0 : s < 123
  · exact rooted_0 s hs (by omega) h0 a ha
  by_cases h1 : s < 175
  · exact rooted_1 s hs (by omega) h1 a ha
  by_cases h2 : s < 190
  · exact rooted_2 s hs (by omega) h2 a ha
  by_cases h3 : s < 221
  · exact rooted_3 s hs (by omega) h3 a ha
  by_cases h4 : s < 237
  · exact rooted_4 s hs (by omega) h4 a ha
  by_cases h5 : s < 246
  · exact rooted_5 s hs (by omega) h5 a ha
  exact rooted_6 s hs (by omega) hu a ha

#print axioms rooted_bound
end UnionClosedBoundary.EightThreeSeven
