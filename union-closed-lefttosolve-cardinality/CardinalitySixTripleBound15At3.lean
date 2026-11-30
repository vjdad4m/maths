import CardinalityFixedUpperTransport
import CardinalitySixTripleBound15At3Orbit0
import CardinalitySixTripleBound15At3Orbit1
import CardinalitySixTripleBound15At3Leaf2
import CardinalitySixTripleBound15At3Leaf3
import CardinalitySixTripleBound15At3Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTripleBoundAt3_15Node1 : ShapeScoreUnsat 11 sixLargeShape 3 (-7) sixTripleBoundAt3_15Fix1 :=
  .orbit 193 sixTripleBoundAt3_15Wires1 sixTripleBoundAt3_15OrbitOK1 sixTripleBoundAt3_15Node2 sixTripleBoundAt3_15Node3

def sixTripleBoundAt3_15Node0 : ShapeScoreUnsat 11 sixLargeShape 3 (-7) sixTripleBoundAt3_15Fix0 :=
  .orbit 69 sixTripleBoundAt3_15Wires0 sixTripleBoundAt3_15OrbitOK0 sixTripleBoundAt3_15Node1 sixTripleBoundAt3_15Node4

def sixTripleBoundAt3_15Upper : Finset ℕ := sixTripleUpper 4008636143

theorem sixTripleBoundAt3_15Values : ∀ q ∈ sixTripleBoundAt3_15Fix0, q.1.testBit 5=true ∧ (q.1∈sixTripleBoundAt3_15Upper ↔ q.2=true) := sixTripleFixed_values 4008636143

theorem sixTripleBoundAt3_15WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 3 (∑ a∈sixTripleBoundAt3_15Upper, singletonMaskScore (3:Fin 11) a) sixTripleBoundAt3_15Fix0) := by
  have h : (∑ a∈sixTripleBoundAt3_15Upper, singletonMaskScore (3:Fin 11) a) = -7 := by decide +kernel
  rw [h]
  exact ⟨sixTripleBoundAt3_15Node0⟩

#print axioms sixTripleBoundAt3_15WitnessCertified
end UnionClosedBoundary.FiniteMask
