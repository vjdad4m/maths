import CardinalityFixedUpperTransport
import CardinalitySixDeepBound7At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_7Upper : Finset ℕ := sixTripleUpper 3900763903

theorem sixDeepBoundAt4_7Values : ∀ q ∈ sixDeepBoundAt4_7Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_7Upper ↔ q.2=true) := sixTripleFixed_values 3900763903

theorem sixDeepBoundAt4_7WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_7Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_7Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_7Upper, singletonMaskScore (4:Fin 11) a) = -76 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_7Node0⟩

#print axioms sixDeepBoundAt4_7WitnessCertified
end UnionClosedBoundary.FiniteMask
