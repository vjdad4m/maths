import CardinalityEightE3Score3Chunk0
import CardinalityEightE3Score3Chunk1

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact3 (b : ℕ) (hb : b ∈ sixMasks) (h : 119 < b)
    (hbA : tripleHigh 119 b = true) (hC : pairCompletion 119 b) : certificateTail 119 b := by
  have cases : ∀ b ∈ sixMasks, 119 < b → tripleHigh 119 b = true →
    pairCompletion 119 b → b = 123 ∨ b = 125 ∨ b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certTail3_0
  · exact certTail3_1
  · exact certTail3_2
  · exact certTail3_3
  · exact certTail3_4
  · exact certTail3_5
  · exact certTail3_6
  · exact certTail3_7
  · exact certTail3_8

end UnionClosedBoundary.EightThreeSevenScore
