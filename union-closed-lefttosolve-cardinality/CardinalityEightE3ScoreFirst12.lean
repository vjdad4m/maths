import CardinalityEightE3Score12Chunk0

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem scoreFirstCompact12 (b : ℕ) (hb : b ∈ sixMasks) (h : 190 < b)
    (hbA : tripleHigh 190 b = true) (hC : pairCompletion 190 b) : certificateTail 190 b := by
  have cases : ∀ b ∈ sixMasks, 190 < b → tripleHigh 190 b = true →
    pairCompletion 190 b → b = 207 := by decide +kernel
  rcases cases b hb h hbA hC with rfl
  · exact certTail12_0

end UnionClosedBoundary.EightThreeSevenScore
