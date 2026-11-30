import CardinalityEightFourSexticNormalizeFirst1Part0
import CardinalityEightFourSexticNormalizeFirst1Part1
import CardinalityEightFourSexticNormalizeFirst1Part2
import CardinalityEightFourSexticNormalizeFirst1Part3
import CardinalityEightFourSexticNormalizeFirst1Part4
import CardinalityEightFourSexticNormalizeFirst1Part5
import CardinalityEightFourSexticNormalizeFirst1Part6
import CardinalityEightFourSexticNormalizeFirst1Part7
import CardinalityEightFourSexticNormalizeFirst1Part8
import CardinalityEightFourSexticNormalizeFirst1Part9
import CardinalityEightFourSexticNormalizeFirst1Part10
import CardinalityEightFourSexticNormalizeFirst1Part11
import CardinalityEightFourSexticNormalizeFirst1Part12
import CardinalityEightFourSexticNormalizeFirst1Part13
import CardinalityEightFourSexticNormalizeFirst1Part14
import CardinalityEightFourSexticNormalizeFirst1Part15
import CardinalityEightFourSexticNormalizeFirst1Part16
import CardinalityEightFourSexticNormalizeFirst1Part17
import CardinalityEightFourSexticNormalizeFirst1Part18
import CardinalityEightFourSexticNormalizeFirst1Part19
import CardinalityEightFourSexticNormalizeFirst1Part20
import CardinalityEightFourSexticNormalizeFirst1Part21
import CardinalityEightFourSexticNormalizeFirst1Part22
import CardinalityEightFourSexticNormalizeFirst1Part23

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics

theorem normalizeFour1 :
    ∀ b ∈ sextics, 95 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 95 b c d := by
  intro b hb hbl c hc hcl d hd hdl
  have cases : ∀ b ∈ sextics, 95 < b → b = 111 ∨ b = 119 ∨ b = 123 ∨ b = 125 ∨ b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 ∨ b = 215 ∨ b = 219 ∨ b = 221 ∨ b = 222 ∨ b = 231 ∨ b = 235 ∨ b = 237 ∨ b = 238 ∨ b = 243 ∨ b = 245 ∨ b = 246 ∨ b = 249 ∨ b = 250 ∨ b = 252 := by decide +kernel
  rcases cases b hb hbl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact normalizePairFour1_0 c hc hcl d hd hdl
  · exact normalizePairFour1_1 c hc hcl d hd hdl
  · exact normalizePairFour1_2 c hc hcl d hd hdl
  · exact normalizePairFour1_3 c hc hcl d hd hdl
  · exact normalizePairFour1_4 c hc hcl d hd hdl
  · exact normalizePairFour1_5 c hc hcl d hd hdl
  · exact normalizePairFour1_6 c hc hcl d hd hdl
  · exact normalizePairFour1_7 c hc hcl d hd hdl
  · exact normalizePairFour1_8 c hc hcl d hd hdl
  · exact normalizePairFour1_9 c hc hcl d hd hdl
  · exact normalizePairFour1_10 c hc hcl d hd hdl
  · exact normalizePairFour1_11 c hc hcl d hd hdl
  · exact normalizePairFour1_12 c hc hcl d hd hdl
  · exact normalizePairFour1_13 c hc hcl d hd hdl
  · exact normalizePairFour1_14 c hc hcl d hd hdl
  · exact normalizePairFour1_15 c hc hcl d hd hdl
  · exact normalizePairFour1_16 c hc hcl d hd hdl
  · exact normalizePairFour1_17 c hc hcl d hd hdl
  · exact normalizePairFour1_18 c hc hcl d hd hdl
  · exact normalizePairFour1_19 c hc hcl d hd hdl
  · exact normalizePairFour1_20 c hc hcl d hd hdl
  · exact normalizePairFour1_21 c hc hcl d hd hdl
  · exact normalizePairFour1_22 c hc hcl d hd hdl
  · exact normalizePairFour1_23 c hc hcl d hd hdl
  · have m : ∀ c ∈ sextics, 250 < c → c = 252 := by decide +kernel
    have u : ∀ d ∈ sextics, d ≤ 252 := by decide +kernel
    have h1 := m c hc hcl
    have h2 := u d hd
    omega
  · have u : ∀ c ∈ sextics, c ≤ 252 := by decide +kernel
    have h1 := u c hc
    omega
end UnionClosedBoundary.FourSexticNormalize
