import CardinalityEightE3Score8Chunk0

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact8 (b : ℕ) (hb : b ∈ sixMasks) (h : 175 < b)
    (hbA : tripleHigh 175 b = true) (hC : pairCompletion 175 b) : certificateTail 175 b := by
  have cases : ∀ b ∈ sixMasks, 175 < b → tripleHigh 175 b = true →
    pairCompletion 175 b → b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 215 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl|rfl|rfl
  · exact certTail8_0
  · exact certTail8_1
  · exact certTail8_2
  · exact certTail8_3
  · exact certTail8_4

end UnionClosedBoundary.EightThreeSevenScore
