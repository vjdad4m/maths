import CardinalityFixedUpperTransport
import CardinalitySixTripleBound15At2Orbit0
import CardinalitySixTripleBound15At2Orbit1
import CardinalitySixTripleBound15At2Leaf2
import CardinalitySixTripleBound15At2Leaf3
import CardinalitySixTripleBound15At2Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTripleBoundAt2_15Node1 : ShapeScoreUnsat 11 sixLargeShape 2 (-7) sixTripleBoundAt2_15Fix1 :=
  .orbit 193 sixTripleBoundAt2_15Wires1 sixTripleBoundAt2_15OrbitOK1 sixTripleBoundAt2_15Node2 sixTripleBoundAt2_15Node3

def sixTripleBoundAt2_15Node0 : ShapeScoreUnsat 11 sixLargeShape 2 (-7) sixTripleBoundAt2_15Fix0 :=
  .orbit 73 sixTripleBoundAt2_15Wires0 sixTripleBoundAt2_15OrbitOK0 sixTripleBoundAt2_15Node1 sixTripleBoundAt2_15Node4

def sixTripleBoundAt2_15Upper : Finset ℕ := sixTripleUpper 4008636143

theorem sixTripleBoundAt2_15Values : ∀ q ∈ sixTripleBoundAt2_15Fix0, q.1.testBit 5=true ∧ (q.1∈sixTripleBoundAt2_15Upper ↔ q.2=true) := sixTripleFixed_values 4008636143

theorem sixTripleBoundAt2_15WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 2 (∑ a∈sixTripleBoundAt2_15Upper, singletonMaskScore (2:Fin 11) a) sixTripleBoundAt2_15Fix0) := by
  have h : (∑ a∈sixTripleBoundAt2_15Upper, singletonMaskScore (2:Fin 11) a) = -7 := by decide +kernel
  rw [h]
  exact ⟨sixTripleBoundAt2_15Node0⟩

#print axioms sixTripleBoundAt2_15WitnessCertified
end UnionClosedBoundary.FiniteMask
