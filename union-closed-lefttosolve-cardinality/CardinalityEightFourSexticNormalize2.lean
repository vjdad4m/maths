import CardinalityEightFourSexticNormalizeFirst2At119
import CardinalityEightFourSexticNormalizeFirst2At123
import CardinalityEightFourSexticNormalizeFirst2At125
import CardinalityEightFourSexticNormalizeFirst2At126
import CardinalityEightFourSexticNormalizeFirst2At159
import CardinalityEightFourSexticNormalizeFirst2At175
import CardinalityEightFourSexticNormalizeFirst2At183
import CardinalityEightFourSexticNormalizeFirst2At187
import CardinalityEightFourSexticNormalizeFirst2At189
import CardinalityEightFourSexticNormalizeFirst2At190
import CardinalityEightFourSexticNormalizeFirst2At207
import CardinalityEightFourSexticNormalizeFirst2At215
import CardinalityEightFourSexticNormalizeFirst2At219
import CardinalityEightFourSexticNormalizeFirst2At221
import CardinalityEightFourSexticNormalizeFirst2At222
import CardinalityEightFourSexticNormalizeFirst2At231
import CardinalityEightFourSexticNormalizeFirst2At235
import CardinalityEightFourSexticNormalizeFirst2At237
import CardinalityEightFourSexticNormalizeFirst2At238
import CardinalityEightFourSexticNormalizeFirst2At243
import CardinalityEightFourSexticNormalizeFirst2At245
import CardinalityEightFourSexticNormalizeFirst2At246
import CardinalityEightFourSexticNormalizeFirst2At249

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
theorem normalizeFour2 :
    ∀ b ∈ sextics, 111 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 111 b c d := by
  intro b hb hbl c hc hcl d hd hdl
  have cases : ∀ b ∈ sextics, 111 < b → b = 119 ∨ b = 123 ∨ b = 125 ∨ b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 ∨ b = 215 ∨ b = 219 ∨ b = 221 ∨ b = 222 ∨ b = 231 ∨ b = 235 ∨ b = 237 ∨ b = 238 ∨ b = 243 ∨ b = 245 ∨ b = 246 ∨ b = 249 ∨ b = 250 ∨ b = 252 := by decide +kernel
  rcases cases b hb hbl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact normalizePairFour2_119 c hc hcl d hd hdl
  · exact normalizePairFour2_123 c hc hcl d hd hdl
  · exact normalizePairFour2_125 c hc hcl d hd hdl
  · exact normalizePairFour2_126 c hc hcl d hd hdl
  · exact normalizePairFour2_159 c hc hcl d hd hdl
  · exact normalizePairFour2_175 c hc hcl d hd hdl
  · exact normalizePairFour2_183 c hc hcl d hd hdl
  · exact normalizePairFour2_187 c hc hcl d hd hdl
  · exact normalizePairFour2_189 c hc hcl d hd hdl
  · exact normalizePairFour2_190 c hc hcl d hd hdl
  · exact normalizePairFour2_207 c hc hcl d hd hdl
  · exact normalizePairFour2_215 c hc hcl d hd hdl
  · exact normalizePairFour2_219 c hc hcl d hd hdl
  · exact normalizePairFour2_221 c hc hcl d hd hdl
  · exact normalizePairFour2_222 c hc hcl d hd hdl
  · exact normalizePairFour2_231 c hc hcl d hd hdl
  · exact normalizePairFour2_235 c hc hcl d hd hdl
  · exact normalizePairFour2_237 c hc hcl d hd hdl
  · exact normalizePairFour2_238 c hc hcl d hd hdl
  · exact normalizePairFour2_243 c hc hcl d hd hdl
  · exact normalizePairFour2_245 c hc hcl d hd hdl
  · exact normalizePairFour2_246 c hc hcl d hd hdl
  · exact normalizePairFour2_249 c hc hcl d hd hdl
  · have m : ∀ c ∈ sextics, 250 < c → c = 252 := by decide +kernel
    have u : ∀ d ∈ sextics, d ≤ 252 := by decide +kernel
    have h1 := m c hc hcl
    have h2 := u d hd
    omega
  · have u : ∀ c ∈ sextics, c ≤ 252 := by decide +kernel
    have h1 := u c hc
    omega

#print axioms normalizeFour2
end UnionClosedBoundary.FourSexticNormalize
