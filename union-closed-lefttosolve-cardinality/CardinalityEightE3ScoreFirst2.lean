import CardinalityEightE3Score2Chunk0
import CardinalityEightE3Score2Chunk1
import CardinalityEightE3Score2Chunk2

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact2 (b : ℕ) (hb : b ∈ sixMasks) (h : 111 < b)
    (hbA : tripleHigh 111 b = true) (hC : pairCompletion 111 b) : certificateTail 111 b := by
  have cases : ∀ b ∈ sixMasks, 111 < b → tripleHigh 111 b = true →
    pairCompletion 111 b → b = 119 ∨ b = 123 ∨ b = 125 ∨ b = 126 ∨ b = 159 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 215 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certTail2_0
  · exact certTail2_1
  · exact certTail2_2
  · exact certTail2_3
  · exact certTail2_4
  · exact certTail2_5
  · exact certTail2_6
  · exact certTail2_7
  · exact certTail2_8
  · exact certTail2_9

end UnionClosedBoundary.EightThreeSevenScore
