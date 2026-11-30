import CardinalityFixedUpperTransport
import CardinalitySixPairBound6At3Orbit0
import CardinalitySixPairBound6At3Leaf1
import CardinalitySixPairBound6At3Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt3_6Node0 : ShapeScoreUnsat 11 sixLargeShape 3 (-7) sixPairBoundAt3_6Fix0 :=
  .orbit 193 sixPairBoundAt3_6Wires0 sixPairBoundAt3_6OrbitOK0 sixPairBoundAt3_6Node1 sixPairBoundAt3_6Node2

def sixPairBoundAt3_6Upper : Finset ℕ := sixTripleUpper 3907583743

theorem sixPairBoundAt3_6Values : ∀ q ∈ sixPairBoundAt3_6Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt3_6Upper ↔ q.2=true) := sixTripleFixed_values 3907583743

theorem sixPairBoundAt3_6WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 3 (∑ a∈sixPairBoundAt3_6Upper, singletonMaskScore (3:Fin 11) a) sixPairBoundAt3_6Fix0) := by
  have h : (∑ a∈sixPairBoundAt3_6Upper, singletonMaskScore (3:Fin 11) a) = -7 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt3_6Node0⟩

#print axioms sixPairBoundAt3_6WitnessCertified
end UnionClosedBoundary.FiniteMask
