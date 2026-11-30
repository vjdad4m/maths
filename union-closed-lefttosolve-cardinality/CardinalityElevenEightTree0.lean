import CardinalityElevenFiveCubeCertLift
import CardinalityElevenEightTree0Orbit0
import CardinalityElevenEightTree0Orbit1
import CardinalityElevenEightTree0Orbit2
import CardinalityElevenEightTree0Orbit3
import CardinalityElevenEightTree0Leaf4
import CardinalityElevenEightTree0Leaf5
import CardinalityElevenEightTree0Leaf6
import CardinalityElevenEightTree0Leaf7
import CardinalityElevenEightTree0Orbit8
import CardinalityElevenEightTree0Orbit9
import CardinalityElevenEightTree0Leaf10
import CardinalityElevenEightTree0Leaf11
import CardinalityElevenEightTree0Leaf12

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def eightTree0Node9 : ShapeUnsat 11 eightTree0Shape eightTree0Fix9 :=
  .orbit 11 eightTree0Wires9 eightTree0OrbitOK9 eightTree0Node10 eightTree0Node11

private def eightTree0Node8 : ShapeUnsat 11 eightTree0Shape eightTree0Fix8 :=
  .orbit 25 eightTree0Wires8 eightTree0OrbitOK8 eightTree0Node9 eightTree0Node12

private def eightTree0Node3 : ShapeUnsat 11 eightTree0Shape eightTree0Fix3 :=
  .orbit 15 eightTree0Wires3 eightTree0OrbitOK3 eightTree0Node4 eightTree0Node5

private def eightTree0Node2 : ShapeUnsat 11 eightTree0Shape eightTree0Fix2 :=
  .orbit 1792 eightTree0Wires2 eightTree0OrbitOK2 eightTree0Node3 eightTree0Node6

private def eightTree0Node1 : ShapeUnsat 11 eightTree0Shape eightTree0Fix1 :=
  .orbit 1027 eightTree0Wires1 eightTree0OrbitOK1 eightTree0Node2 eightTree0Node7

def eightTree0Node0 : ShapeUnsat 11 eightTree0Shape eightTree0Fix0 :=
  .orbit 7 eightTree0Wires0 eightTree0OrbitOK0 eightTree0Node1 eightTree0Node8

theorem cardinalityWeighted_eleven_eight_shape_0
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=eightTree0Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ eightTree0Node0)

#print axioms cardinalityWeighted_eleven_eight_shape_0
end UnionClosedBoundary.FiniteMask
