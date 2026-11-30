import CardinalityElevenFiveCubeCertLift
import CardinalityElevenSixTree21Orbit0
import CardinalityElevenSixTree21Orbit1
import CardinalityElevenSixTree21Orbit2
import CardinalityElevenSixTree21Orbit3
import CardinalityElevenSixTree21Orbit4
import CardinalityElevenSixTree21Leaf5
import CardinalityElevenSixTree21Leaf6
import CardinalityElevenSixTree21Leaf7
import CardinalityElevenSixTree21Leaf8
import CardinalityElevenSixTree21Leaf9
import CardinalityElevenSixTree21Leaf10

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 45000
set_option maxHeartbeats 24000000

private def sixTree21Node4 : ShapeUnsat 11 sixTree21Shape sixTree21Fix4 :=
  .orbit 88 sixTree21Wires4 sixTree21OrbitOK4 sixTree21Node5 sixTree21Node6

private def sixTree21Node3 : ShapeUnsat 11 sixTree21Shape sixTree21Fix3 :=
  .orbit 193 sixTree21Wires3 sixTree21OrbitOK3 sixTree21Node4 sixTree21Node7

private def sixTree21Node2 : ShapeUnsat 11 sixTree21Shape sixTree21Fix2 :=
  .orbit 577 sixTree21Wires2 sixTree21OrbitOK2 sixTree21Node3 sixTree21Node8

private def sixTree21Node1 : ShapeUnsat 11 sixTree21Shape sixTree21Fix1 :=
  .orbit 81 sixTree21Wires1 sixTree21OrbitOK1 sixTree21Node2 sixTree21Node9

def sixTree21Node0 : ShapeUnsat 11 sixTree21Shape sixTree21Fix0 :=
  .orbit 67 sixTree21Wires0 sixTree21OrbitOK0 sixTree21Node1 sixTree21Node10

theorem cardinalityWeighted_eleven_six_shape_21
    {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F, A⊆U)
    (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hmin : ∀ A∈F, A.Nonempty → 3≤A.card) (sh : E.shape=sixTree21Shape) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card :=
  cardinalityWeighted_shape_proof F U E hsub hu hmin (sh.symm ▸ sixTree21Node0)

#print axioms cardinalityWeighted_eleven_six_shape_21
end UnionClosedBoundary.FiniteMask
