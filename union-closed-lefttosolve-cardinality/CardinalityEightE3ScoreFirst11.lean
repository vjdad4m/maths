import CardinalityEightE3Score11Chunk0

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact11 (b : ℕ) (hb : b ∈ sixMasks) (h : 189 < b)
    (hbA : tripleHigh 189 b = true) (hC : pairCompletion 189 b) : certificateTail 189 b := by
  have cases : ∀ b ∈ sixMasks, 189 < b → tripleHigh 189 b = true →
    pairCompletion 189 b → b = 190 ∨ b = 207 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl
  · exact certTail11_0
  · exact certTail11_1

end UnionClosedBoundary.EightThreeSevenScore
