import CardinalityFixedUpperTransport
import CardinalitySixPairBound3At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt4_3Upper : Finset ℕ := sixTripleUpper 3903519999

theorem sixPairBoundAt4_3Values : ∀ q ∈ sixPairBoundAt4_3Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt4_3Upper ↔ q.2=true) := sixTripleFixed_values 3903519999

theorem sixPairBoundAt4_3WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixPairBoundAt4_3Upper, singletonMaskScore (4:Fin 11) a) sixPairBoundAt4_3Fix0) := by
  have h : (∑ a∈sixPairBoundAt4_3Upper, singletonMaskScore (4:Fin 11) a) = -50 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt4_3Node0⟩

#print axioms sixPairBoundAt4_3WitnessCertified
end UnionClosedBoundary.FiniteMask
