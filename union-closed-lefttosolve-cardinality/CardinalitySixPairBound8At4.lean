import CardinalityFixedUpperTransport
import CardinalitySixPairBound8At4Orbit0
import CardinalitySixPairBound8At4Leaf1
import CardinalitySixPairBound8At4Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixPairBoundAt4_8Node0 : ShapeScoreUnsat 11 sixLargeShape 4 (-41) sixPairBoundAt4_8Fix0 :=
  .orbit 194 sixPairBoundAt4_8Wires0 sixPairBoundAt4_8OrbitOK0 sixPairBoundAt4_8Node1 sixPairBoundAt4_8Node2

def sixPairBoundAt4_8Upper : Finset ℕ := sixTripleUpper 3907714303

theorem sixPairBoundAt4_8Values : ∀ q ∈ sixPairBoundAt4_8Fix0, q.1.testBit 5=true ∧ (q.1∈sixPairBoundAt4_8Upper ↔ q.2=true) := sixTripleFixed_values 3907714303

theorem sixPairBoundAt4_8WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixPairBoundAt4_8Upper, singletonMaskScore (4:Fin 11) a) sixPairBoundAt4_8Fix0) := by
  have h : (∑ a∈sixPairBoundAt4_8Upper, singletonMaskScore (4:Fin 11) a) = -41 := by decide +kernel
  rw [h]
  exact ⟨sixPairBoundAt4_8Node0⟩

#print axioms sixPairBoundAt4_8WitnessCertified
end UnionClosedBoundary.FiniteMask
