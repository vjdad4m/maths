import CardinalityFixedUpperTransport
import CardinalitySixDeepBound10At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_10Upper : Finset ℕ := sixTripleUpper 3903389695

theorem sixDeepBoundAt4_10Values : ∀ q ∈ sixDeepBoundAt4_10Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_10Upper ↔ q.2=true) := sixTripleFixed_values 3903389695

theorem sixDeepBoundAt4_10WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_10Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_10Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_10Upper, singletonMaskScore (4:Fin 11) a) = -75 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_10Node0⟩

#print axioms sixDeepBoundAt4_10WitnessCertified
end UnionClosedBoundary.FiniteMask
