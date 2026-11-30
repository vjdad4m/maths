import CardinalityEightThreeSexticNormalize0
import CardinalityEightThreeSexticNormalize1
import CardinalityEightThreeSexticNormalize2
import CardinalityEightThreeSexticNormalize3
import CardinalityEightThreeSexticNormalize4
import CardinalityEightThreeSexticNormalize5
import CardinalityEightThreeSexticNormalize6
import CardinalityEightThreeSexticNormalize7
import CardinalityEightThreeSexticNormalize8
import CardinalityEightThreeSexticNormalize9
import CardinalityEightThreeSexticNormalize10
import CardinalityEightThreeSexticNormalize11
import CardinalityEightThreeSexticNormalize12
import CardinalityEightThreeSexticNormalize13
import CardinalityEightThreeSexticNormalize14
import CardinalityEightThreeSexticNormalize15
import CardinalityEightThreeSexticNormalize16
import CardinalityEightThreeSexticNormalize17
import CardinalityEightThreeSexticNormalize18
import CardinalityEightThreeSexticNormalize19
import CardinalityEightThreeSexticNormalize20
import CardinalityEightThreeSexticNormalize21
import CardinalityEightThreeSexticNormalize22
import CardinalityEightThreeSexticNormalize23
import CardinalityEightThreeSexticNormalize24
import CardinalityEightThreeSexticNormalize25

namespace UnionClosedBoundary.ThreeSexticNormalize
open TwoSexticQuartics

theorem normalized (a b c : ℕ) (ha : a ∈ sextics) (hb : b ∈ sextics)
    (hc : c ∈ sextics) (hab : a < b) (hbc : b < c) : cert a b c := by
  have cases : ∀ a ∈ sextics, a = 63 ∨ a = 95 ∨ a = 111 ∨ a = 119 ∨ a = 123 ∨ a = 125 ∨ a = 126 ∨ a = 159 ∨ a = 175 ∨ a = 183 ∨ a = 187 ∨ a = 189 ∨ a = 190 ∨ a = 207 ∨ a = 215 ∨ a = 219 ∨ a = 221 ∨ a = 222 ∨ a = 231 ∨ a = 235 ∨ a = 237 ∨ a = 238 ∨ a = 243 ∨ a = 245 ∨ a = 246 ∨ a = 249 ∨ a = 250 ∨ a = 252 := by decide +kernel
  have cmax : ∀ u ∈ sextics, u ≤ 252 := by decide +kernel
  have almost : ∀ u ∈ sextics, 250 < u → u = 252 := by decide +kernel
  rcases cases a ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact normalize0 b hb hab c hc hbc
  · exact normalize1 b hb hab c hc hbc
  · exact normalize2 b hb hab c hc hbc
  · exact normalize3 b hb hab c hc hbc
  · exact normalize4 b hb hab c hc hbc
  · exact normalize5 b hb hab c hc hbc
  · exact normalize6 b hb hab c hc hbc
  · exact normalize7 b hb hab c hc hbc
  · exact normalize8 b hb hab c hc hbc
  · exact normalize9 b hb hab c hc hbc
  · exact normalize10 b hb hab c hc hbc
  · exact normalize11 b hb hab c hc hbc
  · exact normalize12 b hb hab c hc hbc
  · exact normalize13 b hb hab c hc hbc
  · exact normalize14 b hb hab c hc hbc
  · exact normalize15 b hb hab c hc hbc
  · exact normalize16 b hb hab c hc hbc
  · exact normalize17 b hb hab c hc hbc
  · exact normalize18 b hb hab c hc hbc
  · exact normalize19 b hb hab c hc hbc
  · exact normalize20 b hb hab c hc hbc
  · exact normalize21 b hb hab c hc hbc
  · exact normalize22 b hb hab c hc hbc
  · exact normalize23 b hb hab c hc hbc
  · exact normalize24 b hb hab c hc hbc
  · exact normalize25 b hb hab c hc hbc
  · have bw := almost b hb hab
    have cw := cmax c hc
    omega
  · have bw := cmax b hb
    omega

#print axioms normalized
end UnionClosedBoundary.ThreeSexticNormalize
