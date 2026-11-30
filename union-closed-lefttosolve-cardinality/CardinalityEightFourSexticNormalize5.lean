import CardinalityEightFourSexticNormalizeFirst5At126
import CardinalityEightFourSexticNormalizeFirst5At159
import CardinalityEightFourSexticNormalizeFirst5At175
import CardinalityEightFourSexticNormalizeFirst5At183
import CardinalityEightFourSexticNormalizeFirst5At187
import CardinalityEightFourSexticNormalizeFirst5At189
import CardinalityEightFourSexticNormalizeFirst5At190
import CardinalityEightFourSexticNormalizeFirst5At207
import CardinalityEightFourSexticNormalizeFirst5At215
import CardinalityEightFourSexticNormalizeFirst5At219
import CardinalityEightFourSexticNormalizeFirst5At221
import CardinalityEightFourSexticNormalizeFirst5At222
import CardinalityEightFourSexticNormalizeFirst5At231
import CardinalityEightFourSexticNormalizeFirst5At235
import CardinalityEightFourSexticNormalizeFirst5At237
import CardinalityEightFourSexticNormalizeFirst5At238
import CardinalityEightFourSexticNormalizeFirst5At243
import CardinalityEightFourSexticNormalizeFirst5At245
import CardinalityEightFourSexticNormalizeFirst5At246
import CardinalityEightFourSexticNormalizeFirst5At249

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics
theorem normalizeFour5 :
    ∀ b ∈ sextics, 125 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 125 b c d := by
  intro b hb hbl c hc hcl d hd hdl
  have cases : ∀ b ∈ sextics, 125 < b → b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 ∨ b = 215 ∨ b = 219 ∨ b = 221 ∨ b = 222 ∨ b = 231 ∨ b = 235 ∨ b = 237 ∨ b = 238 ∨ b = 243 ∨ b = 245 ∨ b = 246 ∨ b = 249 ∨ b = 250 ∨ b = 252 := by decide +kernel
  rcases cases b hb hbl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact normalizePairFour5_126 c hc hcl d hd hdl
  · exact normalizePairFour5_159 c hc hcl d hd hdl
  · exact normalizePairFour5_175 c hc hcl d hd hdl
  · exact normalizePairFour5_183 c hc hcl d hd hdl
  · exact normalizePairFour5_187 c hc hcl d hd hdl
  · exact normalizePairFour5_189 c hc hcl d hd hdl
  · exact normalizePairFour5_190 c hc hcl d hd hdl
  · exact normalizePairFour5_207 c hc hcl d hd hdl
  · exact normalizePairFour5_215 c hc hcl d hd hdl
  · exact normalizePairFour5_219 c hc hcl d hd hdl
  · exact normalizePairFour5_221 c hc hcl d hd hdl
  · exact normalizePairFour5_222 c hc hcl d hd hdl
  · exact normalizePairFour5_231 c hc hcl d hd hdl
  · exact normalizePairFour5_235 c hc hcl d hd hdl
  · exact normalizePairFour5_237 c hc hcl d hd hdl
  · exact normalizePairFour5_238 c hc hcl d hd hdl
  · exact normalizePairFour5_243 c hc hcl d hd hdl
  · exact normalizePairFour5_245 c hc hcl d hd hdl
  · exact normalizePairFour5_246 c hc hcl d hd hdl
  · exact normalizePairFour5_249 c hc hcl d hd hdl
  · have m : ∀ c ∈ sextics, 250 < c → c = 252 := by decide +kernel
    have u : ∀ d ∈ sextics, d ≤ 252 := by decide +kernel
    have h1 := m c hc hcl
    have h2 := u d hd
    omega
  · have u : ∀ c ∈ sextics, c ≤ 252 := by decide +kernel
    have h1 := u c hc
    omega

#print axioms normalizeFour5
end UnionClosedBoundary.FourSexticNormalize
