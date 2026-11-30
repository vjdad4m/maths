import CardinalityNineSingleOuterProofSix0
import CardinalityNineSingleOuterProofSix1
import CardinalityNineSingleOuterProofSix2
import CardinalityNineSingleOuterProofSix3
import CardinalityNineSingleOuterProofExact0_0
import CardinalityNineSingleOuterProofExact0_1
import CardinalityNineSingleOuterProofExact0_2
import CardinalityNineSingleOuterProofExact0_3
import CardinalityNineSingleOuterProofExact0_4
import CardinalityNineSingleOuterProofExact0_5
import CardinalityNineSingleOuterProofExact0_6
import CardinalityNineSingleOuterProofExact1_0
import CardinalityNineSingleOuterProofExact2_0
import CardinalityNineSingleOuterProofExact3_0

namespace UnionClosedBoundary.NineMask

set_option maxHeartbeats 0 in
set_option maxRecDepth 15000 in
theorem oneOuterManyInnerCert : ∀ m ∈ [4,5,6], profileCertificate
    (oneOuterHigh m 0 []) (oneOuterAllowed (oneOuterHigh m 0 []) true none) true
    (oneOuterManyInnerData m).1 (oneOuterManyInnerData m).2 := by decide +kernel

theorem oneOuterStrongSixCert (m : ℕ) (hm : m < 4) : checkedStrongSixes m := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl|rfl
  · exact checkedStrongSixes0
  · exact checkedStrongSixes1
  · exact checkedStrongSixes2
  · exact checkedStrongSixes3

theorem oneOuterExactCert (m l : ℕ) (hm : m < 4) (hl : l ≤ 6) (c : m = 0 ∨ l = 0) :
    checkedOneExact m l := by
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl|rfl
  · rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact checkedOneExact0_0
    · exact checkedOneExact0_1
    · exact checkedOneExact0_2
    · exact checkedOneExact0_3
    · exact checkedOneExact0_4
    · exact checkedOneExact0_5
    · exact checkedOneExact0_6
  · have h : l = 0 := c.resolve_left (by decide)
    rw [h]
    exact checkedOneExact1_0
  · have h : l = 0 := c.resolve_left (by decide)
    rw [h]
    exact checkedOneExact2_0
  · have h : l = 0 := c.resolve_left (by decide)
    rw [h]
    exact checkedOneExact3_0

#print axioms oneOuterManyInnerCert
#print axioms oneOuterStrongSixCert
#print axioms oneOuterExactCert

end UnionClosedBoundary.NineMask
