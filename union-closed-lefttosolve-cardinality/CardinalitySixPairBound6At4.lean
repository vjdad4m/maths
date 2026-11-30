import CardinalityFixedUpperTransport
import CardinalitySixPairBound6At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt4_6Upper : Finset ℕ := sixTripleUpper 3907583743

theorem sixPairBoundAt4_6Values : ∀ q ∈ sixPairBoundAt4_6Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt4_6Upper ↔ q.2=true) := sixTripleFixed_values 3907583743

theorem sixPairBoundAt4_6WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixPairBoundAt4_6Upper, singletonMaskScore (4:Fin 11) a) sixPairBoundAt4_6Fix0) := by
  have h : (∑ a∈sixPairBoundAt4_6Upper, singletonMaskScore (4:Fin 11) a) = -58 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt4_6Node0⟩

#print axioms sixPairBoundAt4_6WitnessCertified
end UnionClosedBoundary.FiniteMask
