import CardinalityFixedUpperTransport
import CardinalitySixPairBound5At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt4_5Upper : Finset ℕ := sixTripleUpper 3907579647

theorem sixPairBoundAt4_5Values : ∀ q ∈ sixPairBoundAt4_5Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt4_5Upper ↔ q.2=true) := sixTripleFixed_values 3907579647

theorem sixPairBoundAt4_5WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixPairBoundAt4_5Upper, singletonMaskScore (4:Fin 11) a) sixPairBoundAt4_5Fix0) := by
  have h : (∑ a∈sixPairBoundAt4_5Upper, singletonMaskScore (4:Fin 11) a) = -49 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt4_5Node0⟩

#print axioms sixPairBoundAt4_5WitnessCertified
end UnionClosedBoundary.FiniteMask
