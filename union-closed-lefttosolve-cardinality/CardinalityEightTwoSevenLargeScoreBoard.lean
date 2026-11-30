import CardinalityEightTwoSevenLargeScoreFirst0
import CardinalityEightTwoSevenLargeScoreFirst1
import CardinalityEightTwoSevenLargeScoreFirst2
import CardinalityEightTwoSevenLargeScoreFirst3
import CardinalityEightTwoSevenLargeScoreFirst4
import CardinalityEightTwoSevenLargeScoreFirst5
import CardinalityEightTwoSevenLargeScoreFirst6
import CardinalityEightTwoSevenLargeScoreFirst7
import CardinalityEightTwoSevenLargeScoreFirst8
import CardinalityEightTwoSevenLargeScoreFirst9
import CardinalityEightTwoSevenLargeScoreFirst10
import CardinalityEightTwoSevenLargeScoreFirst11

namespace UnionClosedBoundary.EightTwoSeven
open Finset
theorem certifiedFour (a b c d : ℕ) (ha : a ∈ sixMasks) (hb : b ∈ sixMasks)
    (hc : c ∈ sixMasks) (hd : d ∈ sixMasks) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hg : fourHighValid a b c d = true) : sourceOfScore [a,b,c,d] := by
  have cm : ∀ a ∈ sixMasks, a = 63 ∨ a = 95 ∨ a = 111 ∨ a = 119 ∨ a = 123 ∨ a = 125 ∨ a = 126 ∨ a = 159 ∨ a = 175 ∨ a = 183 ∨ a = 187 ∨ a = 189 ∨ 190 ≤ a := by decide +kernel
  rcases cm a ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact certifiedFirst0 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst1 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst2 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst3 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst4 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst5 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst6 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst7 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst8 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst9 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst10 b c d hb hc hd hab hbc hcd hg
  · exact certifiedFirst11 b c d hb hc hd hab hbc hcd hg

  have no : ∀ a ∈ sixMasks, 190 ≤ a → ∀ b ∈ sixMasks, a < b → ∀ c ∈ sixMasks,
      b < c → ∀ d ∈ sixMasks, c < d → fourHighValid a b c d ≠ true := by decide +kernel
  exact False.elim (no a ha h b hb hab c hc hbc d hd hcd hg)

#print axioms certifiedFour
end UnionClosedBoundary.EightTwoSeven
