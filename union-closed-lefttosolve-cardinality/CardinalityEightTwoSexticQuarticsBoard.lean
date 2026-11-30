import CardinalityEightTwoSexticQuartics0
import CardinalityEightTwoSexticQuartics1
import CardinalityEightTwoSexticQuartics2
import CardinalityEightTwoSexticQuartics3
import CardinalityEightTwoSexticQuartics4
import CardinalityEightTwoSexticQuartics5
import CardinalityEightTwoSexticQuartics6
import CardinalityEightTwoSexticQuartics7
import CardinalityEightTwoSexticQuartics8
import CardinalityEightTwoSexticQuartics9
import CardinalityEightTwoSexticQuartics10
import CardinalityEightTwoSexticQuartics11
import CardinalityEightTwoSexticQuartics12
import CardinalityEightTwoSexticQuartics13

namespace UnionClosedBoundary.TwoSexticQuartics

theorem verified_qcap (d e : ℕ) (hd : d ∈ sextics) (he : e ∈ sextics) (hlt : d < e) : qcap d e := by
  have c : ∀ d ∈ sextics, d = 63 ∨ d = 95 ∨ d = 111 ∨ d = 119 ∨ d = 123 ∨ d = 125 ∨ d = 126 ∨ d = 159 ∨ d = 175 ∨ d = 183 ∨ d = 187 ∨ d = 189 ∨ d = 190 ∨ d = 207 ∨ d = 215 ∨ d = 219 ∨ d = 221 ∨ d = 222 ∨ d = 231 ∨ d = 235 ∨ d = 237 ∨ d = 238 ∨ d = 243 ∨ d = 245 ∨ d = 246 ∨ d = 249 ∨ d = 250 ∨ d = 252 := by decide +kernel
  rcases c d hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact verified63 e he hlt
  · exact verified95 e he hlt
  · exact verified111 e he hlt
  · exact verified119 e he hlt
  · exact verified123 e he hlt
  · exact verified125 e he hlt
  · exact verified126 e he hlt
  · exact verified159 e he hlt
  · exact verified175 e he hlt
  · exact verified183 e he hlt
  · exact verified187 e he hlt
  · exact verified189 e he hlt
  · exact verified190 e he hlt
  · exact verified207 e he hlt
  · exact verified215 e he hlt
  · exact verified219 e he hlt
  · exact verified221 e he hlt
  · exact verified222 e he hlt
  · exact verified231 e he hlt
  · exact verified235 e he hlt
  · exact verified237 e he hlt
  · exact verified238 e he hlt
  · exact verified243 e he hlt
  · exact verified245 e he hlt
  · exact verified246 e he hlt
  · exact verified249 e he hlt
  · exact verified250 e he hlt
  · exact verified252 e he hlt

#print axioms verified_qcap
end UnionClosedBoundary.TwoSexticQuartics
