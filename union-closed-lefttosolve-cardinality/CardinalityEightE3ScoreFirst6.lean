import CardinalityEightE3Score6Chunk0

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact6 (b : ℕ) (hb : b ∈ sixMasks) (h : 126 < b)
    (hbA : tripleHigh 126 b = true) (hC : pairCompletion 126 b) : certificateTail 126 b := by
  have cases : ∀ b ∈ sixMasks, 126 < b → tripleHigh 126 b = true →
    pairCompletion 126 b → b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 207 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl|rfl|rfl|rfl
  · exact certTail6_0
  · exact certTail6_1
  · exact certTail6_2
  · exact certTail6_3
  · exact certTail6_4
  · exact certTail6_5

end UnionClosedBoundary.EightThreeSevenScore
