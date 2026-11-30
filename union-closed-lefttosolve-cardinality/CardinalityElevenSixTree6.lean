import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree6Orbit0
import CardinalityElevenSixTree6Orbit1
import CardinalityElevenSixTree6Orbit2
import CardinalityElevenSixTree6Orbit3
import CardinalityElevenSixTree6Orbit4
import CardinalityElevenSixTree6Orbit5
import CardinalityElevenSixTree6Leaf6
import CardinalityElevenSixTree6Leaf7
import CardinalityElevenSixTree6Leaf8
import CardinalityElevenSixTree6Leaf9
import CardinalityElevenSixTree6Leaf10
import CardinalityElevenSixTree6Leaf11
import CardinalityElevenSixTree6Leaf12

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree6Node5 : ShapeUnsat 11 sixTree6Shape sixTree6Fix5 :=
  .orbit 387 sixTree6Wires5 sixTree6OrbitOK5 sixTree6Node6 sixTree6Node7

private def sixTree6Node4 : ShapeUnsat 11 sixTree6Shape sixTree6Fix4 :=
  .orbit 448 sixTree6Wires4 sixTree6OrbitOK4 sixTree6Node5 sixTree6Node8

private def sixTree6Node3 : ShapeUnsat 11 sixTree6Shape sixTree6Fix3 :=
  .orbit 97 sixTree6Wires3 sixTree6OrbitOK3 sixTree6Node4 sixTree6Node9

private def sixTree6Node2 : ShapeUnsat 11 sixTree6Shape sixTree6Fix2 :=
  .orbit 67 sixTree6Wires2 sixTree6OrbitOK2 sixTree6Node3 sixTree6Node10

private def sixTree6Node1 : ShapeUnsat 11 sixTree6Shape sixTree6Fix1 :=
  .orbit 7 sixTree6Wires1 sixTree6OrbitOK1 sixTree6Node2 sixTree6Node11

def sixTree6Node0 : ShapeUnsat 11 sixTree6Shape sixTree6Fix0 :=
  .orbit 385 sixTree6Wires0 sixTree6OrbitOK0 sixTree6Node1 sixTree6Node12

theorem cardinalityWeighted_eleven_six_shape_6
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree6Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree6Node0)

#print axioms cardinalityWeighted_eleven_six_shape_6
end UnionClosedBoundary.FiniteMask
