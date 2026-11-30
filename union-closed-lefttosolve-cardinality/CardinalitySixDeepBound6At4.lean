import CardinalityFixedUpperTransport
import CardinalitySixDeepBound6At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_6Upper : Finset ℕ := sixTripleUpper 3901292542

theorem sixDeepBoundAt4_6Values : ∀ q ∈ sixDeepBoundAt4_6Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_6Upper ↔ q.2=true) := sixTripleFixed_values 3901292542

theorem sixDeepBoundAt4_6WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_6Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_6Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_6Upper, singletonMaskScore (4:Fin 11) a) = -77 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_6Node0⟩

#print axioms sixDeepBoundAt4_6WitnessCertified
end UnionClosedBoundary.FiniteMask
