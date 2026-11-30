import CardinalityNineOneSeptInnerSixesPart0_2
import CardinalityNineOneSeptInnerSixesPart1_1
import CardinalityNineOneSeptInnerSixesPart1_2
import CardinalityNineOneSeptInnerSixesPart2_0
import CardinalityNineOneSeptInnerSixesPart2_1
import CardinalityNineOneSeptInnerSixesPart2_2
import CardinalityNineOneSeptInnerSixesPart3_0
import CardinalityNineOneSeptInnerSixesPart3_1
import CardinalityNineOneSeptInnerSixesPart3_2
import CardinalityNineOneSeptInnerSixesPart4_0
import CardinalityNineOneSeptInnerSixesPart4_1
import CardinalityNineOneSeptInnerSixesPart4_2
import CardinalityNineOneSeptInnerSixesPart5_0
import CardinalityNineOneSeptInnerSixesPart5_1
import CardinalityNineOneSeptInnerSixesPart5_2
import CardinalityNineOneSeptInnerSixesPart6_0
import CardinalityNineOneSeptInnerSixesPart6_1
import CardinalityNineOneSeptInnerSixesPart6_2
import CardinalityNineOneSeptInnerSixesPart7_0
import CardinalityNineOneSeptInnerSixesPart7_1
import CardinalityNineOneSeptInnerSixesPart7_2

namespace UnionClosedBoundary.NineMask

theorem checked_inner_sept (p j : ℕ) (hp : p ≤ 7) (hj : j ≤ 2) (c : 2 ≤ p+j) :
    ∃ table, innerSeptChecked p j table := by
  rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · omega
  · omega
  · exact ⟨_,innerSeptCheck0_2⟩
  · omega
  · exact ⟨_,innerSeptCheck1_1⟩
  · exact ⟨_,innerSeptCheck1_2⟩
  · exact ⟨_,innerSeptCheck2_0⟩
  · exact ⟨_,innerSeptCheck2_1⟩
  · exact ⟨_,innerSeptCheck2_2⟩
  · exact ⟨_,innerSeptCheck3_0⟩
  · exact ⟨_,innerSeptCheck3_1⟩
  · exact ⟨_,innerSeptCheck3_2⟩
  · exact ⟨_,innerSeptCheck4_0⟩
  · exact ⟨_,innerSeptCheck4_1⟩
  · exact ⟨_,innerSeptCheck4_2⟩
  · exact ⟨_,innerSeptCheck5_0⟩
  · exact ⟨_,innerSeptCheck5_1⟩
  · exact ⟨_,innerSeptCheck5_2⟩
  · exact ⟨_,innerSeptCheck6_0⟩
  · exact ⟨_,innerSeptCheck6_1⟩
  · exact ⟨_,innerSeptCheck6_2⟩
  · exact ⟨_,innerSeptCheck7_0⟩
  · exact ⟨_,innerSeptCheck7_1⟩
  · exact ⟨_,innerSeptCheck7_2⟩

#print axioms checked_inner_sept

end UnionClosedBoundary.NineMask
