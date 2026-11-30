import CardinalityEightE3Score0Chunk0
import CardinalityEightE3Score0Chunk1
import CardinalityEightE3Score0Chunk2
import CardinalityEightE3Score0Chunk3
import CardinalityEightE3Score0Chunk4
import CardinalityEightE3Score0Chunk5
import CardinalityEightE3Score0Chunk6
import CardinalityEightE3Score0Chunk7
import CardinalityEightE3Score0Chunk8
import CardinalityEightE3Score0Chunk9
import CardinalityEightE3Score0Chunk10
import CardinalityEightE3Score0Chunk11
import CardinalityEightE3Score0Chunk12
import CardinalityEightE3Score0Chunk13
import CardinalityEightE3Score0Chunk14
import CardinalityEightE3Score0Chunk15
import CardinalityEightE3Score0Chunk16
import CardinalityEightE3Score0Chunk17
import CardinalityEightE3Score0Chunk18
import CardinalityEightE3Score0Chunk19

namespace UnionClosedBoundary.EightThreeSevenScore
open EightTwoSeven

theorem certTail0_0 (c : ℕ) (hc : c ∈ pairPool 63 95) : localTail 63 95 c := by
  have cases : ∀ c ∈ pairPool 63 95, c = 111 ∨ c = 119 ∨ c = 123 ∨ c = 125 ∨ c = 126 ∨ c = 159 ∨ c = 175 ∨ c = 183 ∨ c = 187 ∨ c = 189 ∨ c = 190 ∨ c = 207 ∨ c = 215 ∨ c = 219 ∨ c = 221 ∨ c = 222 ∨ ¬ completion 63 95 c := by
    decide +kernel
  rcases cases c hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact certLocal0_0_0
  · exact certLocal0_0_1
  · exact certLocal0_0_2
  · exact certLocal0_0_3
  · exact certLocal0_0_4
  · exact certLocal0_0_5
  · exact certLocal0_0_6
  · exact certLocal0_0_7
  · exact certLocal0_0_8
  · exact certLocal0_0_9
  · exact certLocal0_0_10
  · exact certLocal0_0_11
  · exact certLocal0_0_12
  · exact certLocal0_0_13
  · exact certLocal0_0_14
  · exact certLocal0_0_15
  · intro d hd e he hdE hv
    exact False.elim (h ⟨d,hd,e,he,hdE,hv⟩)

theorem certTail0_1 (c : ℕ) (hc : c ∈ pairPool 63 111) : localTail 63 111 c := by
  have cases : ∀ c ∈ pairPool 63 111, c = 119 ∨ c = 123 ∨ c = 125 ∨ c = 126 ∨ c = 159 ∨ c = 183 ∨ c = 187 ∨ c = 189 ∨ c = 190 ∨ c = 215 ∨ c = 219 ∨ c = 221 ∨ ¬ completion 63 111 c := by
    decide +kernel
  rcases cases c hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact certLocal0_1_0
  · exact certLocal0_1_1
  · exact certLocal0_1_2
  · exact certLocal0_1_3
  · exact certLocal0_1_4
  · exact certLocal0_1_5
  · exact certLocal0_1_6
  · exact certLocal0_1_7
  · exact certLocal0_1_8
  · exact certLocal0_1_9
  · exact certLocal0_1_10
  · exact certLocal0_1_11
  · intro d hd e he hdE hv
    exact False.elim (h ⟨d,hd,e,he,hdE,hv⟩)

theorem certTail0_2 (c : ℕ) (hc : c ∈ pairPool 63 119) : localTail 63 119 c := by
  have cases : ∀ c ∈ pairPool 63 119, c = 123 ∨ c = 125 ∨ c = 126 ∨ c = 159 ∨ c = 175 ∨ c = 187 ∨ c = 189 ∨ c = 190 ∨ c = 207 ∨ c = 219 ∨ c = 221 ∨ ¬ completion 63 119 c := by
    decide +kernel
  rcases cases c hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact certLocal0_2_0
  · exact certLocal0_2_1
  · exact certLocal0_2_2
  · exact certLocal0_2_3
  · exact certLocal0_2_4
  · exact certLocal0_2_5
  · exact certLocal0_2_6
  · exact certLocal0_2_7
  · exact certLocal0_2_8
  · exact certLocal0_2_9
  · exact certLocal0_2_10
  · intro d hd e he hdE hv
    exact False.elim (h ⟨d,hd,e,he,hdE,hv⟩)

theorem certTail0_3 (c : ℕ) (hc : c ∈ pairPool 63 123) : localTail 63 123 c := by
  have cases : ∀ c ∈ pairPool 63 123, c = 125 ∨ c = 126 ∨ c = 159 ∨ c = 175 ∨ c = 183 ∨ c = 189 ∨ c = 190 ∨ c = 207 ∨ c = 215 ∨ c = 221 ∨ ¬ completion 63 123 c := by
    decide +kernel
  rcases cases c hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact certLocal0_3_0
  · exact certLocal0_3_1
  · exact certLocal0_3_2
  · exact certLocal0_3_3
  · exact certLocal0_3_4
  · exact certLocal0_3_5
  · exact certLocal0_3_6
  · exact certLocal0_3_7
  · exact certLocal0_3_8
  · exact certLocal0_3_9
  · intro d hd e he hdE hv
    exact False.elim (h ⟨d,hd,e,he,hdE,hv⟩)

theorem certTail0_6 (c : ℕ) (hc : c ∈ pairPool 63 159) : localTail 63 159 c := by
  have cases : ∀ c ∈ pairPool 63 159, c = 175 ∨ c = 183 ∨ c = 187 ∨ c = 189 ∨ c = 190 ∨ c = 207 ∨ c = 215 ∨ c = 219 ∨ c = 221 ∨ c = 222 ∨ ¬ completion 63 159 c := by
    decide +kernel
  rcases cases c hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  · exact certLocal0_6_0
  · exact certLocal0_6_1
  · exact certLocal0_6_2
  · exact certLocal0_6_3
  · exact certLocal0_6_4
  · exact certLocal0_6_5
  · exact certLocal0_6_6
  · exact certLocal0_6_7
  · exact certLocal0_6_8
  · exact certLocal0_6_9
  · intro d hd e he hdE hv
    exact False.elim (h ⟨d,hd,e,he,hdE,hv⟩)

theorem scoreFirstCompact0 (b : ℕ) (hb : b ∈ sixMasks) (h : 63 < b)
    (hbA : tripleHigh 63 b = true) (hC : pairCompletion 63 b) : certificateTail 63 b := by
  have cases : ∀ b ∈ sixMasks, 63 < b → tripleHigh 63 b = true →
    pairCompletion 63 b → b = 95 ∨ b = 111 ∨ b = 119 ∨ b = 123 ∨ b = 125 ∨ b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 ∨ b = 215 ∨ b = 219 := by decide +kernel
  rcases cases b hb h hbA hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certTail0_0
  · exact certTail0_1
  · exact certTail0_2
  · exact certTail0_3
  · exact certTail0_4
  · exact certTail0_5
  · exact certTail0_6
  · exact certTail0_7
  · exact certTail0_8
  · exact certTail0_9
  · exact certTail0_10
  · exact certTail0_11
  · exact certTail0_12
  · exact certTail0_13
  · exact certTail0_14

end UnionClosedBoundary.EightThreeSevenScore
