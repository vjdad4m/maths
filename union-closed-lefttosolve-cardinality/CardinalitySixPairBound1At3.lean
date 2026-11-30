import CardinalityFixedUpperTransport
import CardinalitySixPairBound1At3Orbit0
import CardinalitySixPairBound1At3Leaf1
import CardinalitySixPairBound1At3Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt3_1Node0 : ShapeScoreUnsat 11 sixLargeShape 3 (-5) sixPairBoundAt3_1Fix0 :=
  .orbit 194 sixPairBoundAt3_1Wires0 sixPairBoundAt3_1OrbitOK0 sixPairBoundAt3_1Node1 sixPairBoundAt3_1Node2

def sixPairBoundAt3_1Upper : Finset ℕ := sixTripleUpper 3903388927

theorem sixPairBoundAt3_1Values : ∀ q ∈ sixPairBoundAt3_1Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt3_1Upper ↔ q.2=true) := sixTripleFixed_values 3903388927

theorem sixPairBoundAt3_1WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 3 (∑ a∈sixPairBoundAt3_1Upper, singletonMaskScore (3:Fin 11) a) sixPairBoundAt3_1Fix0) := by
  have h : (∑ a∈sixPairBoundAt3_1Upper, singletonMaskScore (3:Fin 11) a) = -5 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt3_1Node0⟩

#print axioms sixPairBoundAt3_1WitnessCertified
end UnionClosedBoundary.FiniteMask
