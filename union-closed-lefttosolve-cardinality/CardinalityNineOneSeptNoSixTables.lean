import CardinalityNineOneSeptNoSixPart0
import CardinalityNineOneSeptNoSixPart1
import CardinalityNineOneSeptNoSixPart2
import CardinalityNineOneSeptNoSixPart3
import CardinalityNineOneSeptNoSixPart4
import CardinalityNineOneSeptNoSixPart5
import CardinalityNineOneSeptNoSixPart6
import CardinalityNineOneSeptNoSixPart7

namespace UnionClosedBoundary.NineMask

theorem septFiveChecked (p j : ℕ) (p7 : p ≤ 7) (j2 : j ≤ 2) (o : 2 ≤ p+j) :
    septChecked p j := by
  rcases (show p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · omega
  · omega
  · exact septCheck0_2
  · omega
  · exact septCheck1_1
  · exact septCheck1_2
  · exact septCheck2_0
  · exact septCheck2_1
  · exact septCheck2_2
  · exact septCheck3_0
  · exact septCheck3_1
  · exact septCheck3_2
  · exact septCheck4_0
  · exact septCheck4_1
  · exact septCheck4_2
  · exact septCheck5_0
  · exact septCheck5_1
  · exact septCheck5_2
  · exact septCheck6_0
  · exact septCheck6_1
  · exact septCheck6_2
  · exact septCheck7_0
  · exact septCheck7_1
  · exact septCheck7_2

#print axioms septFiveChecked

end UnionClosedBoundary.NineMask
