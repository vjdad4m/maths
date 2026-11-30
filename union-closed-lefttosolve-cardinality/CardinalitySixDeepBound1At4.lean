import CardinalityFixedUpperTransport
import CardinalitySixDeepBound1At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_1Upper : Finset ℕ := sixTripleUpper 3900768254

theorem sixDeepBoundAt4_1Values : ∀ q ∈ sixDeepBoundAt4_1Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_1Upper ↔ q.2=true) := sixTripleFixed_values 3900768254

theorem sixDeepBoundAt4_1WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_1Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_1Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_1Upper, singletonMaskScore (4:Fin 11) a) = -86 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_1Node0⟩

#print axioms sixDeepBoundAt4_1WitnessCertified
end UnionClosedBoundary.FiniteMask
