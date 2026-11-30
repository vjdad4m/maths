import CardinalityEightE3Score13Chunk0

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact13 (b : ℕ) (hb : b ∈ sixMasks) (h : 207 < b)
    (hbA : tripleHigh 207 b = true) (hC : pairCompletion 207 b) : certificateTail 207 b := by
  have cases : ∀ b ∈ sixMasks, 207 < b → tripleHigh 207 b = true →
    pairCompletion 207 b → b = 215 := by decide +kernel
  rcases cases b hb h hbA hC with rfl
  · exact certTail13_0

end UnionClosedBoundary.EightThreeSevenScore
