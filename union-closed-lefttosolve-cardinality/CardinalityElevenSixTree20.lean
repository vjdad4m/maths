import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree20Orbit0
import CardinalityElevenSixTree20Orbit1
import CardinalityElevenSixTree20Orbit2
import CardinalityElevenSixTree20Orbit3
import CardinalityElevenSixTree20Orbit4
import CardinalityElevenSixTree20Orbit5
import CardinalityElevenSixTree20Orbit6
import CardinalityElevenSixTree20Leaf7
import CardinalityElevenSixTree20Leaf8
import CardinalityElevenSixTree20Leaf9
import CardinalityElevenSixTree20Leaf10
import CardinalityElevenSixTree20Leaf11
import CardinalityElevenSixTree20Leaf12
import CardinalityElevenSixTree20Leaf13
import CardinalityElevenSixTree20Leaf14

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree20Node6 : ShapeUnsat 11 sixTree20Shape sixTree20Fix6 :=
  .orbit 784 sixTree20Wires6 sixTree20OrbitOK6 sixTree20Node7 sixTree20Node8

private def sixTree20Node5 : ShapeUnsat 11 sixTree20Shape sixTree20Fix5 :=
  .orbit 280 sixTree20Wires5 sixTree20OrbitOK5 sixTree20Node6 sixTree20Node9

private def sixTree20Node4 : ShapeUnsat 11 sixTree20Shape sixTree20Fix4 :=
  .orbit 25 sixTree20Wires4 sixTree20OrbitOK4 sixTree20Node5 sixTree20Node10

private def sixTree20Node3 : ShapeUnsat 11 sixTree20Shape sixTree20Fix3 :=
  .orbit 19 sixTree20Wires3 sixTree20OrbitOK3 sixTree20Node4 sixTree20Node11

private def sixTree20Node2 : ShapeUnsat 11 sixTree20Shape sixTree20Fix2 :=
  .orbit 769 sixTree20Wires2 sixTree20OrbitOK2 sixTree20Node3 sixTree20Node12

private def sixTree20Node1 : ShapeUnsat 11 sixTree20Shape sixTree20Fix1 :=
  .orbit 259 sixTree20Wires1 sixTree20OrbitOK1 sixTree20Node2 sixTree20Node13

def sixTree20Node0 : ShapeUnsat 11 sixTree20Shape sixTree20Fix0 :=
  .orbit 273 sixTree20Wires0 sixTree20OrbitOK0 sixTree20Node1 sixTree20Node14

theorem cardinalityWeighted_eleven_six_shape_20
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree20Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree20Node0)

#print axioms cardinalityWeighted_eleven_six_shape_20
end UnionClosedBoundary.FiniteMask
