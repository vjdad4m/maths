import CardinalityNineOneSeptOuterSixesPart0_2
import CardinalityNineOneSeptOuterSixesPart1_1
import CardinalityNineOneSeptOuterSixesPart1_2
import CardinalityNineOneSeptOuterSixesPart2_0
import CardinalityNineOneSeptOuterSixesPart2_1
import CardinalityNineOneSeptOuterSixesPart2_2
import CardinalityNineOneSeptOuterSixesPart3_0
import CardinalityNineOneSeptOuterSixesPart3_1
import CardinalityNineOneSeptOuterSixesPart3_2
import CardinalityNineOneSeptOuterSixesPart4_0
import CardinalityNineOneSeptOuterSixesPart4_1
import CardinalityNineOneSeptOuterSixesPart4_2
import CardinalityNineOneSeptOuterSixesPart5_0
import CardinalityNineOneSeptOuterSixesPart5_1
import CardinalityNineOneSeptOuterSixesPart5_2
import CardinalityNineOneSeptOuterSixesPart6_0
import CardinalityNineOneSeptOuterSixesPart6_1
import CardinalityNineOneSeptOuterSixesPart6_2
import CardinalityNineOneSeptOuterSixesPart7_0
import CardinalityNineOneSeptOuterSixesPart7_1
import CardinalityNineOneSeptOuterSixesPart7_2

namespace UnionClosedBoundary.NineMask

theorem checked_outer_sept (p j : ℕ) (hp : p ≤ 7) (hj : j ≤ 2) (c : 2 ≤ p+j) :
    ∃ table, septOuterChecked p j table := by
  rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · omega
  · omega
  · exact ⟨_,septOuterCheck0_2⟩
  · omega
  · exact ⟨_,septOuterCheck1_1⟩
  · exact ⟨_,septOuterCheck1_2⟩
  · exact ⟨_,septOuterCheck2_0⟩
  · exact ⟨_,septOuterCheck2_1⟩
  · exact ⟨_,septOuterCheck2_2⟩
  · exact ⟨_,septOuterCheck3_0⟩
  · exact ⟨_,septOuterCheck3_1⟩
  · exact ⟨_,septOuterCheck3_2⟩
  · exact ⟨_,septOuterCheck4_0⟩
  · exact ⟨_,septOuterCheck4_1⟩
  · exact ⟨_,septOuterCheck4_2⟩
  · exact ⟨_,septOuterCheck5_0⟩
  · exact ⟨_,septOuterCheck5_1⟩
  · exact ⟨_,septOuterCheck5_2⟩
  · exact ⟨_,septOuterCheck6_0⟩
  · exact ⟨_,septOuterCheck6_1⟩
  · exact ⟨_,septOuterCheck6_2⟩
  · exact ⟨_,septOuterCheck7_0⟩
  · exact ⟨_,septOuterCheck7_1⟩
  · exact ⟨_,septOuterCheck7_2⟩

#print axioms checked_outer_sept

end UnionClosedBoundary.NineMask
