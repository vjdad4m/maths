import CardinalityEightE3ScoreFirst0
import CardinalityEightE3ScoreFirst1
import CardinalityEightE3ScoreFirst2
import CardinalityEightE3ScoreFirst3
import CardinalityEightE3ScoreFirst4
import CardinalityEightE3ScoreFirst5
import CardinalityEightE3ScoreFirst6
import CardinalityEightE3ScoreFirst7
import CardinalityEightE3ScoreFirst8
import CardinalityEightE3ScoreFirst9
import CardinalityEightE3ScoreFirst10
import CardinalityEightE3ScoreFirst11
import CardinalityEightE3ScoreFirst12
import CardinalityEightE3ScoreFirst13

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem allNeeded (a b c d e : ℕ) (ha : a ∈ sixMasks) (hb : b ∈ sixMasks)
    (h0 : a < b) (h1 : tripleHigh a b = true)
    (hc : c ∈ pairPool a b) (hd : d ∈ triplesPool a b c) (he : e ∈ triplesPool a b c)
    (h2 : d < e) (h3 : tripleHigh d e = true) : profitable [a,b,c,d,e] := by
  have comp : pairCompletion a b := ⟨c,hc,d,hd,e,he,h2,h3⟩
  have variants : ∀ a ∈ sixMasks, a = 63 ∨ a = 95 ∨ a = 111 ∨ a = 119 ∨ a = 123 ∨ a = 125 ∨ a = 126 ∨ a = 159 ∨ a = 175 ∨ a = 183 ∨ a = 187 ∨ a = 189 ∨ a = 190 ∨ a = 207 ∨
    (∀ b ∈ sixMasks, a < b → tripleHigh a b = true → ¬ pairCompletion a b) := by
      decide +kernel
  rcases variants a ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact scoreFirstCompact0 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact1 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact2 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact3 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact4 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact5 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact6 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact7 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact8 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact9 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact10 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact11 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact12 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact scoreFirstCompact13 b hb h0 h1 comp c hc d hd e he h2 h3
  · exact False.elim (h b hb h0 h1 comp)

#print axioms allNeeded
end UnionClosedBoundary.EightThreeSevenScore
