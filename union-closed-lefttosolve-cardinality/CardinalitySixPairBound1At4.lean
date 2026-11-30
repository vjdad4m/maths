import CardinalityFixedUpperTransport
import CardinalitySixPairBound1At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt4_1Upper : Finset ℕ := sixTripleUpper 3903388927

theorem sixPairBoundAt4_1Values : ∀ q ∈ sixPairBoundAt4_1Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt4_1Upper ↔ q.2=true) := sixTripleFixed_values 3903388927

theorem sixPairBoundAt4_1WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixPairBoundAt4_1Upper, singletonMaskScore (4:Fin 11) a) sixPairBoundAt4_1Fix0) := by
  have h : (∑ a∈sixPairBoundAt4_1Upper, singletonMaskScore (4:Fin 11) a) = -58 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt4_1Node0⟩

#print axioms sixPairBoundAt4_1WitnessCertified
end UnionClosedBoundary.FiniteMask
