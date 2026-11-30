import CardinalityFixedUpperTransport
import CardinalitySixDeepBound3At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_3Upper : Finset ℕ := sixTripleUpper 3901292543

theorem sixDeepBoundAt4_3Values : ∀ q ∈ sixDeepBoundAt4_3Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_3Upper ↔ q.2=true) := sixTripleFixed_values 3901292543

theorem sixDeepBoundAt4_3WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_3Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_3Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_3Upper, singletonMaskScore (4:Fin 11) a) = -84 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_3Node0⟩

#print axioms sixDeepBoundAt4_3WitnessCertified
end UnionClosedBoundary.FiniteMask
