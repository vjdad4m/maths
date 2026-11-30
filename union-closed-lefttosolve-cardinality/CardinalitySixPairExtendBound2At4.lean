import CardinalityFixedUpperTransport
import CardinalitySixPairExtendBound2At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairExtendBoundAt4_2Upper : Finset ℕ := sixTripleUpper 3903507711

theorem sixPairExtendBoundAt4_2Values : ∀ q ∈ sixPairExtendBoundAt4_2Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairExtendBoundAt4_2Upper ↔ q.2=true) := sixTripleFixed_values 3903507711

theorem sixPairExtendBoundAt4_2WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixPairExtendBoundAt4_2Upper, singletonMaskScore (4:Fin 11) a) sixPairExtendBoundAt4_2Fix0) := by
  have h : (∑ a∈sixPairExtendBoundAt4_2Upper, singletonMaskScore (4:Fin 11) a) = -31 := by decide +kernel
  rw [h]
  exact ⟨sixPairExtendBoundAt4_2Node0⟩

#print axioms sixPairExtendBoundAt4_2WitnessCertified
end UnionClosedBoundary.FiniteMask
