import CardinalityEightE3Score1Chunk0
import CardinalityEightE3Score1Chunk1
import CardinalityEightE3Score1Chunk2
import CardinalityEightE3Score1Chunk3
import CardinalityEightE3Score1Chunk4
import CardinalityEightE3Score1Chunk5
import CardinalityEightE3Score1Chunk6
import CardinalityEightE3Score1Chunk7
import CardinalityEightE3Score1Chunk8
import CardinalityEightE3Score1Chunk9
import CardinalityEightE3Score1Chunk10
import CardinalityEightE3Score1Chunk11

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem certTail1_0 (c : ℕ) (hc : c ∈ pairPool 95 111) : localTail 95 111 c := by
  have cases : ∀ c ∈ pairPool 95 111, c = 119 ∨ c = 123 ∨ c = 125 ∨ c = 126 ∨ c = 159 ∨ c = 183 ∨ c = 187 ∨ c = 189 ∨ c = 190 ∨ c = 215 ∨ c = 219 ∨ c = 221 ∨ ¬ completion 95 111 c := by
    decide +kernel
  rcases cases c hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact certLocal1_0_0
  · exact certLocal1_0_1
  · exact certLocal1_0_2
  · exact certLocal1_0_3
  · exact certLocal1_0_4
  · exact certLocal1_0_5
  · exact certLocal1_0_6
  · exact certLocal1_0_7
  · exact certLocal1_0_8
  · exact certLocal1_0_9
  · exact certLocal1_0_10
  · exact certLocal1_0_11
  · intro d hd e he hdE hv
    exact False.elim (h ⟨d,hd,e,he,hdE,hv⟩)

theorem certTail1_1 (c : ℕ) (hc : c ∈ pairPool 95 119) : localTail 95 119 c := by
  have cases : ∀ c ∈ pairPool 95 119, c = 123 ∨ c = 125 ∨ c = 126 ∨ c = 159 ∨ c = 175 ∨ c = 187 ∨ c = 189 ∨ c = 190 ∨ c = 207 ∨ c = 219 ∨ c = 221 ∨ ¬ completion 95 119 c := by
    decide +kernel
  rcases cases c hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact certLocal1_1_0
  · exact certLocal1_1_1
  · exact certLocal1_1_2
  · exact certLocal1_1_3
  · exact certLocal1_1_4
  · exact certLocal1_1_5
  · exact certLocal1_1_6
  · exact certLocal1_1_7
  · exact certLocal1_1_8
  · exact certLocal1_1_9
  · exact certLocal1_1_10
  · intro d hd e he hdE hv
    exact False.elim (h ⟨d,hd,e,he,hdE,hv⟩)

theorem certTail1_2 (c : ℕ) (hc : c ∈ pairPool 95 123) : localTail 95 123 c := by
  have cases : ∀ c ∈ pairPool 95 123, c = 125 ∨ c = 126 ∨ c = 159 ∨ c = 175 ∨ c = 183 ∨ c = 189 ∨ c = 190 ∨ c = 207 ∨ c = 215 ∨ c = 221 ∨ ¬ completion 95 123 c := by
    decide +kernel
  rcases cases c hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact certLocal1_2_0
  · exact certLocal1_2_1
  · exact certLocal1_2_2
  · exact certLocal1_2_3
  · exact certLocal1_2_4
  · exact certLocal1_2_5
  · exact certLocal1_2_6
  · exact certLocal1_2_7
  · exact certLocal1_2_8
  · exact certLocal1_2_9
  · intro d hd e he hdE hv
    exact False.elim (h ⟨d,hd,e,he,hdE,hv⟩)

theorem certTail1_5 (c : ℕ) (hc : c ∈ pairPool 95 159) : localTail 95 159 c := by
  have cases : ∀ c ∈ pairPool 95 159, c = 175 ∨ c = 183 ∨ c = 187 ∨ c = 189 ∨ c = 190 ∨ c = 207 ∨ c = 215 ∨ c = 219 ∨ c = 221 ∨ c = 222 ∨ ¬ completion 95 159 c := by
    decide +kernel
  rcases cases c hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact certLocal1_5_0
  · exact certLocal1_5_1
  · exact certLocal1_5_2
  · exact certLocal1_5_3
  · exact certLocal1_5_4
  · exact certLocal1_5_5
  · exact certLocal1_5_6
  · exact certLocal1_5_7
  · exact certLocal1_5_8
  · exact certLocal1_5_9
  · intro d hd e he hdE hv
    exact False.elim (h ⟨d,hd,e,he,hdE,hv⟩)

theorem scoreFirstCompact1 (b : ℕ) (hb : b ∈ sixMasks) (h : 95 < b)
    (hbA : tripleHigh 95 b = true) (hC : pairCompletion 95 b) : certificateTail 95 b := by
  have cases : ∀ b ∈ sixMasks, 95 < b → tripleHigh 95 b = true →
    pairCompletion 95 b → b = 111 ∨ b = 119 ∨ b = 123 ∨ b = 125 ∨ b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 ∨ b = 215 ∨ b = 219 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certTail1_0
  · exact certTail1_1
  · exact certTail1_2
  · exact certTail1_3
  · exact certTail1_4
  · exact certTail1_5
  · exact certTail1_6
  · exact certTail1_7
  · exact certTail1_8
  · exact certTail1_9
  · exact certTail1_10
  · exact certTail1_11
  · exact certTail1_12
  · exact certTail1_13

end UnionClosedBoundary.EightThreeSevenScore
