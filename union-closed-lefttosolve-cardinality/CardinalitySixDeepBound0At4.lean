import CardinalityFixedUpperTransport
import CardinalitySixDeepBound0At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_0Upper : Finset ℕ := sixTripleUpper 3900768255

theorem sixDeepBoundAt4_0Values : ∀ q ∈ sixDeepBoundAt4_0Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_0Upper ↔ q.2=true) := sixTripleFixed_values 3900768255

theorem sixDeepBoundAt4_0WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_0Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_0Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_0Upper, singletonMaskScore (4:Fin 11) a) = -93 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_0Node0⟩

#print axioms sixDeepBoundAt4_0WitnessCertified
end UnionClosedBoundary.FiniteMask
