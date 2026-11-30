import CardinalityEightFourSexticNormalize0
import CardinalityEightFourSexticNormalize1
import CardinalityEightFourSexticNormalize2
import CardinalityEightFourSexticNormalize3
import CardinalityEightFourSexticNormalize4
import CardinalityEightFourSexticNormalize5
import CardinalityEightFourSexticNormalize6
import CardinalityEightFourSexticNormalize7
import CardinalityEightFourSexticNormalize8
import CardinalityEightFourSexticNormalize9
import CardinalityEightFourSexticNormalize10
import CardinalityEightFourSexticNormalize11
import CardinalityEightFourSexticNormalize12
import CardinalityEightFourSexticNormalize13
import CardinalityEightFourSexticNormalize14
import CardinalityEightFourSexticNormalize15
import CardinalityEightFourSexticNormalize16
import CardinalityEightFourSexticNormalize17
import CardinalityEightFourSexticNormalize18
import CardinalityEightFourSexticNormalize19
import CardinalityEightFourSexticNormalize20
import CardinalityEightFourSexticNormalize21
import CardinalityEightFourSexticNormalize22
import CardinalityEightFourSexticNormalize23
import CardinalityEightFourSexticNormalize24

namespace UnionClosedBoundary.FourSexticNormalize
open TwoSexticQuartics

theorem normalized4 (a b c d : ℕ) (ha : a ∈ sextics) (hb : b ∈ sextics)
    (hc : c ∈ sextics) (hd : d ∈ sextics) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    cert4 a b c d := by
  have cases : ∀ a ∈ sextics, a = 63 ∨ a = 95 ∨ a = 111 ∨ a = 119 ∨ a = 123 ∨ a = 125 ∨ a = 126 ∨ a = 159 ∨ a = 175 ∨ a = 183 ∨ a = 187 ∨ a = 189 ∨ a = 190 ∨ a = 207 ∨ a = 215 ∨ a = 219 ∨ a = 221 ∨ a = 222 ∨ a = 231 ∨ a = 235 ∨ a = 237 ∨ a = 238 ∨ a = 243 ∨ a = 245 ∨ a = 246 ∨ a = 249 ∨ a = 250 ∨ a = 252 := by decide +kernel
  have cmax : ∀ u ∈ sextics, u ≤ 252 := by decide +kernel
  have tail : ∀ u ∈ sextics, 249 < u → u = 250 ∨ u = 252 := by decide +kernel
  rcases cases a ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact normalizeFour0 b hb hab c hc hbc d hd hcd
  · exact normalizeFour1 b hb hab c hc hbc d hd hcd
  · exact normalizeFour2 b hb hab c hc hbc d hd hcd
  · exact normalizeFour3 b hb hab c hc hbc d hd hcd
  · exact normalizeFour4 b hb hab c hc hbc d hd hcd
  · exact normalizeFour5 b hb hab c hc hbc d hd hcd
  · exact normalizeFour6 b hb hab c hc hbc d hd hcd
  · exact normalizeFour7 b hb hab c hc hbc d hd hcd
  · exact normalizeFour8 b hb hab c hc hbc d hd hcd
  · exact normalizeFour9 b hb hab c hc hbc d hd hcd
  · exact normalizeFour10 b hb hab c hc hbc d hd hcd
  · exact normalizeFour11 b hb hab c hc hbc d hd hcd
  · exact normalizeFour12 b hb hab c hc hbc d hd hcd
  · exact normalizeFour13 b hb hab c hc hbc d hd hcd
  · exact normalizeFour14 b hb hab c hc hbc d hd hcd
  · exact normalizeFour15 b hb hab c hc hbc d hd hcd
  · exact normalizeFour16 b hb hab c hc hbc d hd hcd
  · exact normalizeFour17 b hb hab c hc hbc d hd hcd
  · exact normalizeFour18 b hb hab c hc hbc d hd hcd
  · exact normalizeFour19 b hb hab c hc hbc d hd hcd
  · exact normalizeFour20 b hb hab c hc hbc d hd hcd
  · exact normalizeFour21 b hb hab c hc hbc d hd hcd
  · exact normalizeFour22 b hb hab c hc hbc d hd hcd
  · exact normalizeFour23 b hb hab c hc hbc d hd hcd
  · exact normalizeFour24 b hb hab c hc hbc d hd hcd
  · have dc := cmax d hd
    rcases tail b hb (by omega) with h|h
    · rcases tail c hc (by omega) with h'|h' <;> omega
    · omega
  · have dc := cmax d hd
    rcases tail b hb (by omega) with h|h
    · rcases tail c hc (by omega) with h'|h' <;> omega
    · omega
  · have dc := cmax d hd
    rcases tail b hb (by omega) with h|h
    · rcases tail c hc (by omega) with h'|h' <;> omega
    · omega

#print axioms normalized4
end UnionClosedBoundary.FourSexticNormalize
