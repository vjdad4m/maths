import CardinalityFixedUpperTransport
import CardinalitySixPairBound3At3Orbit0
import CardinalitySixPairBound3At3Orbit1
import CardinalitySixPairBound3At3Leaf2
import CardinalitySixPairBound3At3Leaf3
import CardinalitySixPairBound3At3Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixPairBoundAt3_3Node1 : ShapeScoreUnsat 11 sixLargeShape 3 (-14) sixPairBoundAt3_3Fix1 :=
  .orbit 67 sixPairBoundAt3_3Wires1 sixPairBoundAt3_3OrbitOK1 sixPairBoundAt3_3Node2 sixPairBoundAt3_3Node3

def sixPairBoundAt3_3Node0 : ShapeScoreUnsat 11 sixLargeShape 3 (-14) sixPairBoundAt3_3Fix0 :=
  .orbit 194 sixPairBoundAt3_3Wires0 sixPairBoundAt3_3OrbitOK0 sixPairBoundAt3_3Node1 sixPairBoundAt3_3Node4

def sixPairBoundAt3_3Upper : Finset ℕ := sixTripleUpper 3903519999

theorem sixPairBoundAt3_3Values : ∀ q ∈ sixPairBoundAt3_3Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt3_3Upper ↔ q.2=true) := sixTripleFixed_values 3903519999

theorem sixPairBoundAt3_3WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 3 (∑ a∈sixPairBoundAt3_3Upper, singletonMaskScore (3:Fin 11) a) sixPairBoundAt3_3Fix0) := by
  have h : (∑ a∈sixPairBoundAt3_3Upper, singletonMaskScore (3:Fin 11) a) = -14 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt3_3Node0⟩

#print axioms sixPairBoundAt3_3WitnessCertified
end UnionClosedBoundary.FiniteMask
