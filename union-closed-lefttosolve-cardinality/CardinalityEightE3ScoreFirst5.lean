import CardinalityEightE3Score5Chunk0

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact5 (b : ℕ) (hb : b ∈ sixMasks) (h : 125 < b)
    (hbA : tripleHigh 125 b = true) (hC : pairCompletion 125 b) : certificateTail 125 b := by
  have cases : ∀ b ∈ sixMasks, 125 < b → tripleHigh 125 b = true →
    pairCompletion 125 b → b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 190 ∨ b = 207 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certTail5_0
  · exact certTail5_1
  · exact certTail5_2
  · exact certTail5_3
  · exact certTail5_4
  · exact certTail5_5
  · exact certTail5_6

end UnionClosedBoundary.EightThreeSevenScore
