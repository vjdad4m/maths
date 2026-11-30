import CardinalityEightFourSexticNormalizeFirst4At125
import CardinalityEightFourSexticNormalizeFirst4At126
import CardinalityEightFourSexticNormalizeFirst4At159
import CardinalityEightFourSexticNormalizeFirst4At175
import CardinalityEightFourSexticNormalizeFirst4At183
import CardinalityEightFourSexticNormalizeFirst4At187
import CardinalityEightFourSexticNormalizeFirst4At189
import CardinalityEightFourSexticNormalizeFirst4At190
import CardinalityEightFourSexticNormalizeFirst4At207
import CardinalityEightFourSexticNormalizeFirst4At215
import CardinalityEightFourSexticNormalizeFirst4At219
import CardinalityEightFourSexticNormalizeFirst4At221
import CardinalityEightFourSexticNormalizeFirst4At222
import CardinalityEightFourSexticNormalizeFirst4At231
import CardinalityEightFourSexticNormalizeFirst4At235
import CardinalityEightFourSexticNormalizeFirst4At237
import CardinalityEightFourSexticNormalizeFirst4At238
import CardinalityEightFourSexticNormalizeFirst4At243
import CardinalityEightFourSexticNormalizeFirst4At245
import CardinalityEightFourSexticNormalizeFirst4At246
import CardinalityEightFourSexticNormalizeFirst4At249

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
theorem normalizeFour4 :
    ∀ b ∈ sextics, 123 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 123 b c d := by
  intro b hb hbl c hc hcl d hd hdl
  have cases : ∀ b ∈ sextics, 123 < b → b = 125 ∨ b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 ∨ b = 215 ∨ b = 219 ∨ b = 221 ∨ b = 222 ∨ b = 231 ∨ b = 235 ∨ b = 237 ∨ b = 238 ∨ b = 243 ∨ b = 245 ∨ b = 246 ∨ b = 249 ∨ b = 250 ∨ b = 252 := by decide +kernel
  rcases cases b hb hbl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact normalizePairFour4_125 c hc hcl d hd hdl
  · exact normalizePairFour4_126 c hc hcl d hd hdl
  · exact normalizePairFour4_159 c hc hcl d hd hdl
  · exact normalizePairFour4_175 c hc hcl d hd hdl
  · exact normalizePairFour4_183 c hc hcl d hd hdl
  · exact normalizePairFour4_187 c hc hcl d hd hdl
  · exact normalizePairFour4_189 c hc hcl d hd hdl
  · exact normalizePairFour4_190 c hc hcl d hd hdl
  · exact normalizePairFour4_207 c hc hcl d hd hdl
  · exact normalizePairFour4_215 c hc hcl d hd hdl
  · exact normalizePairFour4_219 c hc hcl d hd hdl
  · exact normalizePairFour4_221 c hc hcl d hd hdl
  · exact normalizePairFour4_222 c hc hcl d hd hdl
  · exact normalizePairFour4_231 c hc hcl d hd hdl
  · exact normalizePairFour4_235 c hc hcl d hd hdl
  · exact normalizePairFour4_237 c hc hcl d hd hdl
  · exact normalizePairFour4_238 c hc hcl d hd hdl
  · exact normalizePairFour4_243 c hc hcl d hd hdl
  · exact normalizePairFour4_245 c hc hcl d hd hdl
  · exact normalizePairFour4_246 c hc hcl d hd hdl
  · exact normalizePairFour4_249 c hc hcl d hd hdl
  · have m : ∀ c ∈ sextics, 250 < c → c = 252 := by decide +kernel
    have u : ∀ d ∈ sextics, d ≤ 252 := by decide +kernel
    have h1 := m c hc hcl
    have h2 := u d hd
    omega
  · have u : ∀ c ∈ sextics, c ≤ 252 := by decide +kernel
    have h1 := u c hc
    omega

#print axioms normalizeFour4
end UnionClosedBoundary.FourSexticNormalize
