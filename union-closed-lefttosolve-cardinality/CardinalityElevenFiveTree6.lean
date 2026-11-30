import CardinalityElevenFiveCubeCertLift
import CardinalityElevenFiveTree6Orbit0
import CardinalityElevenFiveTree6Orbit1
import CardinalityElevenFiveTree6Orbit2
import CardinalityElevenFiveTree6Orbit3
import CardinalityElevenFiveTree6Orbit4
import CardinalityElevenFiveTree6Leaf5
import CardinalityElevenFiveTree6Leaf6
import CardinalityElevenFiveTree6Leaf7
import CardinalityElevenFiveTree6Leaf8
import CardinalityElevenFiveTree6Leaf9
import CardinalityElevenFiveTree6Orbit10
import CardinalityElevenFiveTree6Orbit11
import CardinalityElevenFiveTree6Leaf12
import CardinalityElevenFiveTree6Leaf13
import CardinalityElevenFiveTree6Leaf14

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def fiveTree6Node11 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix11 :=
  .orbit 268 fiveTree6Wires11 fiveTree6OrbitOK11 fiveTree6Node12 fiveTree6Node13

private def fiveTree6Node10 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix10 :=
  .orbit 261 fiveTree6Wires10 fiveTree6OrbitOK10 fiveTree6Node11 fiveTree6Node14

private def fiveTree6Node4 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix4 :=
  .orbit 387 fiveTree6Wires4 fiveTree6OrbitOK4 fiveTree6Node5 fiveTree6Node6

private def fiveTree6Node3 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix3 :=
  .orbit 896 fiveTree6Wires3 fiveTree6OrbitOK3 fiveTree6Node4 fiveTree6Node7

private def fiveTree6Node2 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix2 :=
  .orbit 7 fiveTree6Wires2 fiveTree6OrbitOK2 fiveTree6Node3 fiveTree6Node8

private def fiveTree6Node1 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix1 :=
  .orbit 385 fiveTree6Wires1 fiveTree6OrbitOK1 fiveTree6Node2 fiveTree6Node9

def fiveTree6Node0 : ShapeUnsat 11 fiveTree6Shape fiveTree6Fix0 :=
  .orbit 131 fiveTree6Wires0 fiveTree6OrbitOK0 fiveTree6Node1 fiveTree6Node10

theorem cardinalityWeighted_eleven_five_shape_6
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=fiveTree6Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ fiveTree6Node0)

#print axioms cardinalityWeighted_eleven_five_shape_6
end UnionClosedBoundary.FiniteMask
