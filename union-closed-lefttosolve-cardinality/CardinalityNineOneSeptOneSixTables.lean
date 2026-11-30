import CardinalityNineOneSeptOneSixPart0_2
import CardinalityNineOneSeptOneSixPart1_1
import CardinalityNineOneSeptOneSixPart1_2
import CardinalityNineOneSeptOneSixPart2_0
import CardinalityNineOneSeptOneSixPart2_1
import CardinalityNineOneSeptOneSixPart2_2
import CardinalityNineOneSeptOneSixPart3_0
import CardinalityNineOneSeptOneSixPart3_1
import CardinalityNineOneSeptOneSixPart3_2
import CardinalityNineOneSeptOneSixPart4_0
import CardinalityNineOneSeptOneSixPart4_1
import CardinalityNineOneSeptOneSixPart4_2
import CardinalityNineOneSeptOneSixPart5_0
import CardinalityNineOneSeptOneSixPart5_1
import CardinalityNineOneSeptOneSixPart5_2
import CardinalityNineOneSeptOneSixPart6_0
import CardinalityNineOneSeptOneSixPart6_1
import CardinalityNineOneSeptOneSixPart6_2
import CardinalityNineOneSeptOneSixPart7_0
import CardinalityNineOneSeptOneSixPart7_1
import CardinalityNineOneSeptOneSixPart7_2

namespace UnionClosedBoundary.NineMask

theorem checked_sept_sextic (p j : ℕ) (p7 : p ≤ 7) (j2 : j ≤ 2) (lo : 2 ≤ p+j) :
    ∃ table, SeptSexticChecked p j table := by
  rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · omega
  · omega
  · exact ⟨_,checkedSeptSextic0_2⟩
  · omega
  · exact ⟨_,checkedSeptSextic1_1⟩
  · exact ⟨_,checkedSeptSextic1_2⟩
  · exact ⟨_,checkedSeptSextic2_0⟩
  · exact ⟨_,checkedSeptSextic2_1⟩
  · exact ⟨_,checkedSeptSextic2_2⟩
  · exact ⟨_,checkedSeptSextic3_0⟩
  · exact ⟨_,checkedSeptSextic3_1⟩
  · exact ⟨_,checkedSeptSextic3_2⟩
  · exact ⟨_,checkedSeptSextic4_0⟩
  · exact ⟨_,checkedSeptSextic4_1⟩
  · exact ⟨_,checkedSeptSextic4_2⟩
  · exact ⟨_,checkedSeptSextic5_0⟩
  · exact ⟨_,checkedSeptSextic5_1⟩
  · exact ⟨_,checkedSeptSextic5_2⟩
  · exact ⟨_,checkedSeptSextic6_0⟩
  · exact ⟨_,checkedSeptSextic6_1⟩
  · exact ⟨_,checkedSeptSextic6_2⟩
  · exact ⟨_,checkedSeptSextic7_0⟩
  · exact ⟨_,checkedSeptSextic7_1⟩
  · exact ⟨_,checkedSeptSextic7_2⟩

#print axioms checked_sept_sextic

end UnionClosedBoundary.NineMask
