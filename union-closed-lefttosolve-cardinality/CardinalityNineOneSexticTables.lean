import CardinalityNineOneSexticProof0_2
import CardinalityNineOneSexticProof0_3
import CardinalityNineOneSexticProof1_1
import CardinalityNineOneSexticProof1_2
import CardinalityNineOneSexticProof1_3
import CardinalityNineOneSexticProof2_0
import CardinalityNineOneSexticProof2_1
import CardinalityNineOneSexticProof2_2
import CardinalityNineOneSexticProof2_3
import CardinalityNineOneSexticProof3_0
import CardinalityNineOneSexticProof3_1
import CardinalityNineOneSexticProof3_2
import CardinalityNineOneSexticProof3_3
import CardinalityNineOneSexticProof4_0
import CardinalityNineOneSexticProof4_1
import CardinalityNineOneSexticProof4_2
import CardinalityNineOneSexticProof4_3
import CardinalityNineOneSexticProof5_0
import CardinalityNineOneSexticProof5_1
import CardinalityNineOneSexticProof5_2
import CardinalityNineOneSexticProof5_3
import CardinalityNineOneSexticProof6_0
import CardinalityNineOneSexticProof6_1
import CardinalityNineOneSexticProof6_2
import CardinalityNineOneSexticProof6_3
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.NineMask
theorem checked_one_sextic_board (p j : ℕ) (hp : p ≤ 6) (hj : j ≤ 3) (n : 2 ≤ p+j) :
    ∃ d, oneSexticChecked p j d := by
  let a : Fin 7 := ⟨p,by omega⟩
  let b : Fin 4 := ⟨j,by omega⟩
  have q : 2 ≤ a.val+b.val := n
  have h : ∃ d, oneSexticChecked a.val b.val d := by
    clear_value a b
    fin_cases a <;> fin_cases b
    · norm_num at q
    · norm_num at q
    · exact ⟨oneSextic0_2Data,oneSextic0_2⟩
    · exact ⟨oneSextic0_3Data,oneSextic0_3⟩
    · norm_num at q
    · exact ⟨oneSextic1_1Data,oneSextic1_1⟩
    · exact ⟨oneSextic1_2Data,oneSextic1_2⟩
    · exact ⟨oneSextic1_3Data,oneSextic1_3⟩
    · exact ⟨oneSextic2_0Data,oneSextic2_0⟩
    · exact ⟨oneSextic2_1Data,oneSextic2_1⟩
    · exact ⟨oneSextic2_2Data,oneSextic2_2⟩
    · exact ⟨oneSextic2_3Data,oneSextic2_3⟩
    · exact ⟨oneSextic3_0Data,oneSextic3_0⟩
    · exact ⟨oneSextic3_1Data,oneSextic3_1⟩
    · exact ⟨oneSextic3_2Data,oneSextic3_2⟩
    · exact ⟨oneSextic3_3Data,oneSextic3_3⟩
    · exact ⟨oneSextic4_0Data,oneSextic4_0⟩
    · exact ⟨oneSextic4_1Data,oneSextic4_1⟩
    · exact ⟨oneSextic4_2Data,oneSextic4_2⟩
    · exact ⟨oneSextic4_3Data,oneSextic4_3⟩
    · exact ⟨oneSextic5_0Data,oneSextic5_0⟩
    · exact ⟨oneSextic5_1Data,oneSextic5_1⟩
    · exact ⟨oneSextic5_2Data,oneSextic5_2⟩
    · exact ⟨oneSextic5_3Data,oneSextic5_3⟩
    · exact ⟨oneSextic6_0Data,oneSextic6_0⟩
    · exact ⟨oneSextic6_1Data,oneSextic6_1⟩
    · exact ⟨oneSextic6_2Data,oneSextic6_2⟩
    · exact ⟨oneSextic6_3Data,oneSextic6_3⟩
  exact h

#print axioms checked_one_sextic_board

end UnionClosedBoundary.NineMask
