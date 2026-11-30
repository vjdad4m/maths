import CardinalityFixedUpperTransport
import CardinalitySixPairBound7At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt4_7Upper : Finset ℕ := sixTripleUpper 3907710207

theorem sixPairBoundAt4_7Values : ∀ q ∈ sixPairBoundAt4_7Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt4_7Upper ↔ q.2=true) := sixTripleFixed_values 3907710207

theorem sixPairBoundAt4_7WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixPairBoundAt4_7Upper, singletonMaskScore (4:Fin 11) a) sixPairBoundAt4_7Fix0) := by
  have h : (∑ a∈sixPairBoundAt4_7Upper, singletonMaskScore (4:Fin 11) a) = -32 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt4_7Node0⟩

#print axioms sixPairBoundAt4_7WitnessCertified
end UnionClosedBoundary.FiniteMask
