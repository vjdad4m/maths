import CardinalityEightE3Score4Chunk0
import CardinalityEightE3Score4Chunk1

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact4 (b : ℕ) (hb : b ∈ sixMasks) (h : 123 < b)
    (hbA : tripleHigh 123 b = true) (hC : pairCompletion 123 b) : certificateTail 123 b := by
  have cases : ∀ b ∈ sixMasks, 123 < b → tripleHigh 123 b = true →
    pairCompletion 123 b → b = 125 ∨ b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 189 ∨ b = 190 ∨ b = 207 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certTail4_0
  · exact certTail4_1
  · exact certTail4_2
  · exact certTail4_3
  · exact certTail4_4
  · exact certTail4_5
  · exact certTail4_6
  · exact certTail4_7

end UnionClosedBoundary.EightThreeSevenScore
