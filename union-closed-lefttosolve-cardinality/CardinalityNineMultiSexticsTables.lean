import CardinalityNineMultiSexticsPart0_0
import CardinalityNineMultiSexticsPart0_1
import CardinalityNineMultiSexticsPart0_2
import CardinalityNineMultiSexticsPart0_3
import CardinalityNineMultiSexticsPart1_0
import CardinalityNineMultiSexticsPart1_1
import CardinalityNineMultiSexticsPart1_2

namespace UnionClosedBoundary.NineMask

theorem pairSexticChecked (t : Bool) (p q r : ℕ) (h : pairValid t p q r) :
    profileCertificate (pairSexticHigh t p q r) (pairSexticAllowed (pairSexticHigh t p q r)) true
      (pairSexticData t p q r).1 (pairSexticData t p q r).2 := by
  have qt : r < 5 := by cases t <;> have e := h.2.2.1 <;> simp [pairLane] at e <;> omega
  have c : checkedPairSextic t p q := by
    have boundP := h.1
    have boundQ := h.2.1
    cases t
    · change p ≤ 3 at boundP
      change q ≤ 3 at boundQ
      rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl|rfl|rfl|rfl <;>
        rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl|rfl|rfl|rfl
      · exact certPair0_0_0
      · exact certPair0_0_1
      · exact certPair0_0_2
      · exact certPair0_0_3
      · exact certPair0_1_0
      · exact certPair0_1_1
      · exact certPair0_1_2
      · exact certPair0_1_3
      · exact certPair0_2_0
      · exact certPair0_2_1
      · exact certPair0_2_2
      · exact certPair0_2_3
      · exact certPair0_3_0
      · exact certPair0_3_1
      · exact certPair0_3_2
      · exact certPair0_3_3

    · change p ≤ 2 at boundP
      change q ≤ 2 at boundQ
      rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl|rfl|rfl <;>
        rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl|rfl|rfl
      · exact certPair1_0_0
      · exact certPair1_0_1
      · exact certPair1_0_2
      · exact certPair1_1_0
      · exact certPair1_1_1
      · exact certPair1_1_2
      · exact certPair1_2_0
      · exact certPair1_2_1
      · exact certPair1_2_2
  exact c ⟨r,qt⟩ h

#print axioms pairSexticChecked

end UnionClosedBoundary.NineMask
