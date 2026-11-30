import CardinalityRankFourCase0
import CardinalityRankFourCase1
import CardinalityRankFourCase2
import CardinalityRankFourCase3
import CardinalityRankFourCase4
import CardinalityRankFourCase5
import CardinalityRankFourCase6
import CardinalityRankFourCase7
import CardinalityRankFourCase8
import CardinalityRankFourCase9
import CardinalityRankFourCase10
import CardinalityRankFourCase11
import CardinalityRankFourCase12
import CardinalityRankFourCase13
import CardinalityRankFourCase14
import CardinalityRankFourCase15
import CardinalityRankFourCase16
import CardinalityRankFourCase17
import CardinalityRankFourCase18
import CardinalityRankFourCase19
import CardinalityRankFourCase20
import CardinalityRankFourCase21
import CardinalityRankFourCase22
import CardinalityRankFourCase23

namespace UnionClosedBoundary
open Finset

theorem rankFourOrbitLaw (k : ℕ) (h : k<24) :
    ∃ u : Fin 6→ℕ,∃ i₀ : Fin 6,0<u i₀ ∧
      ∀ J : Finset (Finset (Fin 6)),(∀ A∈J,∀ B∈J,A∪B∈J) →
        (∀ A∈J,∀ C∈rankFourRootFamily (rankFourOrbitCode k),A∪C∈J) →
        (0≤∑ A∈J,maskWeightedIntrinsic u A) ∧ (0≤∑ A∈J,maskWeightedOrdinary u A) := by
  have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨vaughanLift4_0Weights,0,by decide,rankFourCase0_law⟩
  · exact ⟨vaughanLift4_1Weights,0,by decide,rankFourCase1_law⟩
  · exact ⟨vaughanLift4_2Weights,0,by decide,rankFourCase2_law⟩
  · exact ⟨vaughanLift4_3Weights,0,by decide,rankFourCase3_law⟩
  · exact ⟨vaughanLift4_4Weights,0,by decide,rankFourCase4_law⟩
  · exact ⟨vaughanLift4_5Weights,0,by decide,rankFourCase5_law⟩
  · exact ⟨vaughanLift4_6Weights,0,by decide,rankFourCase6_law⟩
  · exact ⟨vaughanLift4_7Weights,0,by decide,rankFourCase7_law⟩
  · exact ⟨vaughanLift4_8Weights,0,by decide,rankFourCase8_law⟩
  · exact ⟨vaughanLift4_9Weights,0,by decide,rankFourCase9_law⟩
  · exact ⟨vaughanLift4_10Weights,0,by decide,rankFourCase10_law⟩
  · exact ⟨vaughanLift4_11Weights,0,by decide,rankFourCase11_law⟩
  · exact ⟨vaughanLift4_12Weights,0,by decide,rankFourCase12_law⟩
  · exact ⟨vaughanLift4_13Weights,0,by decide,rankFourCase13_law⟩
  · exact ⟨vaughanLift4_14Weights,0,by decide,rankFourCase14_law⟩
  · exact ⟨vaughanLift4_15Weights,0,by decide,rankFourCase15_law⟩
  · exact ⟨vaughanLift4_16Weights,0,by decide,rankFourCase16_law⟩
  · exact ⟨vaughanLift4_17Weights,0,by decide,rankFourCase17_law⟩
  · exact ⟨vaughanLift4_18Weights,0,by decide,rankFourCase18_law⟩
  · exact ⟨vaughanLift4_19Weights,0,by decide,rankFourCase19_law⟩
  · exact ⟨vaughanLift4_20Weights,0,by decide,rankFourCase20_law⟩
  · exact ⟨vaughanLift4_21Weights,0,by decide,rankFourCase21_law⟩
  · exact ⟨vaughanLift4_22Weights,0,by decide,rankFourCase22_law⟩
  · exact ⟨vaughanLift4_23Weights,0,by decide,rankFourCase23_law⟩

#print axioms rankFourOrbitLaw
end UnionClosedBoundary
