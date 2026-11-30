import CardinalityEightFourSexticNormalizeFirst0Part0
import CardinalityEightFourSexticNormalizeFirst0Part1
import CardinalityEightFourSexticNormalizeFirst0Part2
import CardinalityEightFourSexticNormalizeFirst0Part3
import CardinalityEightFourSexticNormalizeFirst0Part4
import CardinalityEightFourSexticNormalizeFirst0Part5
import CardinalityEightFourSexticNormalizeFirst0Part6
import CardinalityEightFourSexticNormalizeFirst0Part7
import CardinalityEightFourSexticNormalizeFirst0Part8
import CardinalityEightFourSexticNormalizeFirst0Part9
import CardinalityEightFourSexticNormalizeFirst0Part10
import CardinalityEightFourSexticNormalizeFirst0Part11
import CardinalityEightFourSexticNormalizeFirst0Part12
import CardinalityEightFourSexticNormalizeFirst0Part13
import CardinalityEightFourSexticNormalizeFirst0Part14
import CardinalityEightFourSexticNormalizeFirst0Part15
import CardinalityEightFourSexticNormalizeFirst0Part16
import CardinalityEightFourSexticNormalizeFirst0Part17
import CardinalityEightFourSexticNormalizeFirst0Part18
import CardinalityEightFourSexticNormalizeFirst0Part19
import CardinalityEightFourSexticNormalizeFirst0Part20
import CardinalityEightFourSexticNormalizeFirst0Part21
import CardinalityEightFourSexticNormalizeFirst0Part22
import CardinalityEightFourSexticNormalizeFirst0Part23
import CardinalityEightFourSexticNormalizeFirst0Part24

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics

theorem normalizeFour0 :
    ∀ b ∈ sextics, 63 < b → ∀ c ∈ sextics, b < c → ∀ d ∈ sextics, c < d → cert4 63 b c d := by
  intro b hb hbl c hc hcl d hd hdl
  have cases : ∀ b ∈ sextics, 63 < b → b = 95 ∨ b = 111 ∨ b = 119 ∨ b = 123 ∨ b = 125 ∨ b = 126 ∨ b = 159 ∨ b = 175 ∨ b = 183 ∨ b = 187 ∨ b = 189 ∨ b = 190 ∨ b = 207 ∨ b = 215 ∨ b = 219 ∨ b = 221 ∨ b = 222 ∨ b = 231 ∨ b = 235 ∨ b = 237 ∨ b = 238 ∨ b = 243 ∨ b = 245 ∨ b = 246 ∨ b = 249 ∨ b = 250 ∨ b = 252 := by decide +kernel
  rcases cases b hb hbl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact normalizePairFour0_0 c hc hcl d hd hdl
  · exact normalizePairFour0_1 c hc hcl d hd hdl
  · exact normalizePairFour0_2 c hc hcl d hd hdl
  · exact normalizePairFour0_3 c hc hcl d hd hdl
  · exact normalizePairFour0_4 c hc hcl d hd hdl
  · exact normalizePairFour0_5 c hc hcl d hd hdl
  · exact normalizePairFour0_6 c hc hcl d hd hdl
  · exact normalizePairFour0_7 c hc hcl d hd hdl
  · exact normalizePairFour0_8 c hc hcl d hd hdl
  · exact normalizePairFour0_9 c hc hcl d hd hdl
  · exact normalizePairFour0_10 c hc hcl d hd hdl
  · exact normalizePairFour0_11 c hc hcl d hd hdl
  · exact normalizePairFour0_12 c hc hcl d hd hdl
  · exact normalizePairFour0_13 c hc hcl d hd hdl
  · exact normalizePairFour0_14 c hc hcl d hd hdl
  · exact normalizePairFour0_15 c hc hcl d hd hdl
  · exact normalizePairFour0_16 c hc hcl d hd hdl
  · exact normalizePairFour0_17 c hc hcl d hd hdl
  · exact normalizePairFour0_18 c hc hcl d hd hdl
  · exact normalizePairFour0_19 c hc hcl d hd hdl
  · exact normalizePairFour0_20 c hc hcl d hd hdl
  · exact normalizePairFour0_21 c hc hcl d hd hdl
  · exact normalizePairFour0_22 c hc hcl d hd hdl
  · exact normalizePairFour0_23 c hc hcl d hd hdl
  · exact normalizePairFour0_24 c hc hcl d hd hdl
  · have m : ∀ c ∈ sextics, 250 < c → c = 252 := by decide +kernel
    have u : ∀ d ∈ sextics, d ≤ 252 := by decide +kernel
    have h1 := m c hc hcl
    have h2 := u d hd
    omega
  · have u : ∀ c ∈ sextics, c ≤ 252 := by decide +kernel
    have h1 := u c hc
    omega
end UnionClosedBoundary.FourSexticNormalize
