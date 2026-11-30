import CardinalityFixedUpperTransport
import CardinalitySixDeepBound11At4Orbit0
import CardinalitySixDeepBound11At4Leaf1
import CardinalitySixDeepBound11At4Leaf2

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

def sixDeepBoundAt4_11Node0 : ShapeScoreUnsat 11 sixLargeShape 4 (-75) sixDeepBoundAt4_11Fix0 :=
  .orbit 193 sixDeepBoundAt4_11Wires0 sixDeepBoundAt4_11OrbitOK0 sixDeepBoundAt4_11Node1 sixDeepBoundAt4_11Node2

def sixDeepBoundAt4_11Upper : Finset ℕ := sixTripleUpper 3938516991

theorem sixDeepBoundAt4_11Values : ∀ q ∈ sixDeepBoundAt4_11Fix0, q.1.testBit 5=true ∧ (q.1∈sixDeepBoundAt4_11Upper ↔ q.2=true) := sixTripleFixed_values 3938516991

theorem sixDeepBoundAt4_11WitnessCertified : Nonempty
    (ShapeScoreUnsat 11 sixLargeShape 4 (∑ a∈sixDeepBoundAt4_11Upper, singletonMaskScore (4:Fin 11) a) sixDeepBoundAt4_11Fix0) := by
  have h : (∑ a∈sixDeepBoundAt4_11Upper, singletonMaskScore (4:Fin 11) a) = -75 := by decide +kernel
  rw [h]
  exact ⟨sixDeepBoundAt4_11Node0⟩

#print axioms sixDeepBoundAt4_11WitnessCertified
end UnionClosedBoundary.FiniteMask
