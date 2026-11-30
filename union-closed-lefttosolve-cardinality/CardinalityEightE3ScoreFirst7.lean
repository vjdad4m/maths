import CardinalityEightE3Score7Chunk0
import CardinalityEightE3Score7Chunk1

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact7 (b : ℕ) (hb : b ∈ sixMasks) (h : 159 < b)
    (hbA : tripleHigh 159 b = true) (hC : pairCompletion 159 b) : certificateTail 159 b := by
  have cases : ∀ b ∈ sixMasks, 159 < b → tripleHigh 159 b = true →
    pairCompletion 159 b → b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 ∨ b = 215 ∨ b = 219 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certTail7_0
  · exact certTail7_1
  · exact certTail7_2
  · exact certTail7_3
  · exact certTail7_4
  · exact certTail7_5
  · exact certTail7_6
  · exact certTail7_7

end UnionClosedBoundary.EightThreeSevenScore
