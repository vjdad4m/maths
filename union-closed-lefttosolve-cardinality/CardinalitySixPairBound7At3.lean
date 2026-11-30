import CardinalityFixedUpperTransport
import CardinalitySixPairBound7At3Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt3_7Upper : Finset ℕ := sixTripleUpper 3907710207

theorem sixPairBoundAt3_7Values : ∀ q ∈ sixPairBoundAt3_7Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt3_7Upper ↔ q.2=true) := sixTripleFixed_values 3907710207

theorem sixPairBoundAt3_7WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 3 (∑ a∈sixPairBoundAt3_7Upper, singletonMaskScore (3:Fin 11) a) sixPairBoundAt3_7Fix0) := by
  have h : (∑ a∈sixPairBoundAt3_7Upper, singletonMaskScore (3:Fin 11) a) = -32 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt3_7Node0⟩

#print axioms sixPairBoundAt3_7WitnessCertified
end UnionClosedBoundary.FiniteMask
