import CardinalityFixedUpperTransport
import CardinalitySixPairExtendBound2At3Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairExtendBoundAt3_2Upper : Finset ℕ := sixTripleUpper 3903507711

theorem sixPairExtendBoundAt3_2Values : ∀ q ∈ sixPairExtendBoundAt3_2Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairExtendBoundAt3_2Upper ↔ q.2=true) := sixTripleFixed_values 3903507711

theorem sixPairExtendBoundAt3_2WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 3 (∑ a∈sixPairExtendBoundAt3_2Upper, singletonMaskScore (3:Fin 11) a) sixPairExtendBoundAt3_2Fix0) := by
  have h : (∑ a∈sixPairExtendBoundAt3_2Upper, singletonMaskScore (3:Fin 11) a) = -31 := by decide +kernel
  rw [h]
  exact ⟨sixPairExtendBoundAt3_2Node0⟩

#print axioms sixPairExtendBoundAt3_2WitnessCertified
end UnionClosedBoundary.FiniteMask
