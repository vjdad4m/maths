import CardinalityEightE3Score9Chunk0

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact9 (b : ℕ) (hb : b ∈ sixMasks) (h : 183 < b)
    (hbA : tripleHigh 183 b = true) (hC : pairCompletion 183 b) : certificateTail 183 b := by
  have cases : ∀ b ∈ sixMasks, 183 < b → tripleHigh 183 b = true →
    pairCompletion 183 b → b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl|rfl
  · exact certTail9_0
  · exact certTail9_1
  · exact certTail9_2
  · exact certTail9_3

end UnionClosedBoundary.EightThreeSevenScore
