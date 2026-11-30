import CardinalityFixedUpperTransport
import CardinalitySixDeepBound9At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_9Upper : Finset ℕ := sixTripleUpper 3901292539

theorem sixDeepBoundAt4_9Values : ∀ q ∈ sixDeepBoundAt4_9Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_9Upper ↔ q.2=true) := sixTripleFixed_values 3901292539

theorem sixDeepBoundAt4_9WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_9Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_9Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_9Upper, singletonMaskScore (4:Fin 11) a) = -76 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_9Node0⟩

#print axioms sixDeepBoundAt4_9WitnessCertified
end UnionClosedBoundary.FiniteMask
