import CardinalityFixedUpperTransport
import CardinalitySixPairBound8At3Orbit0
import CardinalitySixPairBound8At3Orbit1
import CardinalitySixPairBound8At3Leaf2
import CardinalitySixPairBound8At3Leaf3
import CardinalitySixPairBound8At3Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixPairBoundAt3_8Node1 : ShapeScoreUnsat 11 sixLargeShape 3 (-24) sixPairBoundAt3_8Fix1 :=
  .orbit 67 sixPairBoundAt3_8Wires1 sixPairBoundAt3_8OrbitOK1 sixPairBoundAt3_8Node2 sixPairBoundAt3_8Node3

def sixPairBoundAt3_8Node0 : ShapeScoreUnsat 11 sixLargeShape 3 (-24) sixPairBoundAt3_8Fix0 :=
  .orbit 194 sixPairBoundAt3_8Wires0 sixPairBoundAt3_8OrbitOK0 sixPairBoundAt3_8Node1 sixPairBoundAt3_8Node4

def sixPairBoundAt3_8Upper : Finset ℕ := sixTripleUpper 3907714303

theorem sixPairBoundAt3_8Values : ∀ q ∈ sixPairBoundAt3_8Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt3_8Upper ↔ q.2=true) := sixTripleFixed_values 3907714303

theorem sixPairBoundAt3_8WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 3 (∑ a∈sixPairBoundAt3_8Upper, singletonMaskScore (3:Fin 11) a) sixPairBoundAt3_8Fix0) := by
  have h : (∑ a∈sixPairBoundAt3_8Upper, singletonMaskScore (3:Fin 11) a) = -24 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt3_8Node0⟩

#print axioms sixPairBoundAt3_8WitnessCertified
end UnionClosedBoundary.FiniteMask
