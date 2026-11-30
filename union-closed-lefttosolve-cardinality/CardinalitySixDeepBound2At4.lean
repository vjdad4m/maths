import CardinalityFixedUpperTransport
import CardinalitySixDeepBound2At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_2Upper : Finset ℕ := sixTripleUpper 3900767999

theorem sixDeepBoundAt4_2Values : ∀ q ∈ sixDeepBoundAt4_2Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_2Upper ↔ q.2=true) := sixTripleFixed_values 3900767999

theorem sixDeepBoundAt4_2WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_2Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_2Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_2Upper, singletonMaskScore (4:Fin 11) a) = -85 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_2Node0⟩

#print axioms sixDeepBoundAt4_2WitnessCertified
end UnionClosedBoundary.FiniteMask
