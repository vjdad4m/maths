import CardinalityFixedUpperTransport
import CardinalitySixTripleBound15At4Orbit0
import CardinalitySixTripleBound15At4Orbit1
import CardinalitySixTripleBound15At4Leaf2
import CardinalitySixTripleBound15At4Leaf3
import CardinalitySixTripleBound15At4Leaf4

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTripleBoundAt4_15Node1 : ShapeScoreUnsat 11 sixLargeShape 4 (-7) sixTripleBoundAt4_15Fix1 :=
  .orbit 193 sixTripleBoundAt4_15Wires1 sixTripleBoundAt4_15OrbitOK1 sixTripleBoundAt4_15Node2 sixTripleBoundAt4_15Node3

def sixTripleBoundAt4_15Node0 : ShapeScoreUnsat 11 sixLargeShape 4 (-7) sixTripleBoundAt4_15Fix0 :=
  .orbit 69 sixTripleBoundAt4_15Wires0 sixTripleBoundAt4_15OrbitOK0 sixTripleBoundAt4_15Node1 sixTripleBoundAt4_15Node4

def sixTripleBoundAt4_15Upper : Finset ℕ := sixTripleUpper 4008636143

theorem sixTripleBoundAt4_15Values : ∀ q ∈ sixTripleBoundAt4_15Fix0, q.1.testBit 5=true ∧ (q.1∈sixTripleBoundAt4_15Upper ↔ q.2=true) := sixTripleFixed_values 4008636143

theorem sixTripleBoundAt4_15WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixTripleBoundAt4_15Upper, singletonMaskScore (4:Fin 11) a) sixTripleBoundAt4_15Fix0) := by
  have h : (∑ a∈sixTripleBoundAt4_15Upper, singletonMaskScore (4:Fin 11) a) = -7 := by decide +kernel
  rw [h]
  exact ⟨sixTripleBoundAt4_15Node0⟩

#print axioms sixTripleBoundAt4_15WitnessCertified
end UnionClosedBoundary.FiniteMask
