import CardinalityFixedUpperTransport
import CardinalitySixDeepBound4At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_4Upper : Finset ℕ := sixTripleUpper 3900767998

theorem sixDeepBoundAt4_4Values : ∀ q ∈ sixDeepBoundAt4_4Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_4Upper ↔ q.2=true) := sixTripleFixed_values 3900767998

theorem sixDeepBoundAt4_4WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_4Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_4Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_4Upper, singletonMaskScore (4:Fin 11) a) = -78 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_4Node0⟩

#print axioms sixDeepBoundAt4_4WitnessCertified
end UnionClosedBoundary.FiniteMask
