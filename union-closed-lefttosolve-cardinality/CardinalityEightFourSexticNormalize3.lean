import CardinalityEightFourSexticNormalizeFirst3At123
import CardinalityEightFourSexticNormalizeFirst3At125
import CardinalityEightFourSexticNormalizeFirst3At126
import CardinalityEightFourSexticNormalizeFirst3At159
import CardinalityEightFourSexticNormalizeFirst3At175
import CardinalityEightFourSexticNormalizeFirst3At183
import CardinalityEightFourSexticNormalizeFirst3At187
import CardinalityEightFourSexticNormalizeFirst3At189
import CardinalityEightFourSexticNormalizeFirst3At190
import CardinalityEightFourSexticNormalizeFirst3At207
import CardinalityEightFourSexticNormalizeFirst3At215
import CardinalityEightFourSexticNormalizeFirst3At219
import CardinalityEightFourSexticNormalizeFirst3At221
import CardinalityEightFourSexticNormalizeFirst3At222
import CardinalityEightFourSexticNormalizeFirst3At231
import CardinalityEightFourSexticNormalizeFirst3At235
import CardinalityEightFourSexticNormalizeFirst3At237
import CardinalityEightFourSexticNormalizeFirst3At238
import CardinalityEightFourSexticNormalizeFirst3At243
import CardinalityEightFourSexticNormalizeFirst3At245
import CardinalityEightFourSexticNormalizeFirst3At246
import CardinalityEightFourSexticNormalizeFirst3At249

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
theorem normalizeFour3 :
    ∀ b ∈ sextics, 119 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 119 b c d := by
  intro b hb hbl c hc hcl d hd hdl
  have cases : ∀ b ∈ sextics, 119 < b → b = 123 ∨ b = 125 ∨ b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 ∨ b = 215 ∨ b = 219 ∨ b = 221 ∨ b = 222 ∨ b = 231 ∨ b = 235 ∨ b = 237 ∨ b = 238 ∨ b = 243 ∨ b = 245 ∨ b = 246 ∨ b = 249 ∨ b = 250 ∨ b = 252 := by decide +kernel
  rcases cases b hb hbl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact normalizePairFour3_123 c hc hcl d hd hdl
  · exact normalizePairFour3_125 c hc hcl d hd hdl
  · exact normalizePairFour3_126 c hc hcl d hd hdl
  · exact normalizePairFour3_159 c hc hcl d hd hdl
  · exact normalizePairFour3_175 c hc hcl d hd hdl
  · exact normalizePairFour3_183 c hc hcl d hd hdl
  · exact normalizePairFour3_187 c hc hcl d hd hdl
  · exact normalizePairFour3_189 c hc hcl d hd hdl
  · exact normalizePairFour3_190 c hc hcl d hd hdl
  · exact normalizePairFour3_207 c hc hcl d hd hdl
  · exact normalizePairFour3_215 c hc hcl d hd hdl
  · exact normalizePairFour3_219 c hc hcl d hd hdl
  · exact normalizePairFour3_221 c hc hcl d hd hdl
  · exact normalizePairFour3_222 c hc hcl d hd hdl
  · exact normalizePairFour3_231 c hc hcl d hd hdl
  · exact normalizePairFour3_235 c hc hcl d hd hdl
  · exact normalizePairFour3_237 c hc hcl d hd hdl
  · exact normalizePairFour3_238 c hc hcl d hd hdl
  · exact normalizePairFour3_243 c hc hcl d hd hdl
  · exact normalizePairFour3_245 c hc hcl d hd hdl
  · exact normalizePairFour3_246 c hc hcl d hd hdl
  · exact normalizePairFour3_249 c hc hcl d hd hdl
  · have m : ∀ c ∈ sextics, 250 < c → c = 252 := by decide +kernel
    have u : ∀ d ∈ sextics, d ≤ 252 := by decide +kernel
    have h1 := m c hc hcl
    have h2 := u d hd
    omega
  · have u : ∀ c ∈ sextics, c ≤ 252 := by decide +kernel
    have h1 := u c hc
    omega

#print axioms normalizeFour3
end UnionClosedBoundary.FourSexticNormalize
