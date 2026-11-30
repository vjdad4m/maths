import CardinalityFixedUpperTransport
import CardinalitySixPairBound5At3Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt3_5Upper : Finset ℕ := sixTripleUpper 3907579647

theorem sixPairBoundAt3_5Values : ∀ q ∈ sixPairBoundAt3_5Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt3_5Upper ↔ q.2=true) := sixTripleFixed_values 3907579647

theorem sixPairBoundAt3_5WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 3 (∑ a∈sixPairBoundAt3_5Upper, singletonMaskScore (3:Fin 11) a) sixPairBoundAt3_5Fix0) := by
  have h : (∑ a∈sixPairBoundAt3_5Upper, singletonMaskScore (3:Fin 11) a) = -15 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt3_5Node0⟩

#print axioms sixPairBoundAt3_5WitnessCertified
end UnionClosedBoundary.FiniteMask
