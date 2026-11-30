import CardinalityFixedUpperTransport
import CardinalitySixDeepBound5At4Leaf0

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_5Upper : Finset ℕ := sixTripleUpper 3900767983

theorem sixDeepBoundAt4_5Values : ∀ q ∈ sixDeepBoundAt4_5Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_5Upper ↔ q.2=true) := sixTripleFixed_values 3900767983

theorem sixDeepBoundAt4_5WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_5Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_5Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_5Upper, singletonMaskScore (4:Fin 11) a) = -77 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_5Node0⟩

#print axioms sixDeepBoundAt4_5WitnessCertified
end UnionClosedBoundary.FiniteMask
