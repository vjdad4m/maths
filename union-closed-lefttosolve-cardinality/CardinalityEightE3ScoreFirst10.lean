import CardinalityEightE3Score10Chunk0

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact10 (b : ℕ) (hb : b ∈ sixMasks) (h : 187 < b)
    (hbA : tripleHigh 187 b = true) (hC : pairCompletion 187 b) : certificateTail 187 b := by
  have cases : ∀ b ∈ sixMasks, 187 < b → tripleHigh 187 b = true →
    pairCompletion 187 b → b = 189 ∨ b = 190 ∨ b = 207 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl
  · exact certTail10_0
  · exact certTail10_1
  · exact certTail10_2

end UnionClosedBoundary.EightThreeSevenScore
