import EulerianGridFour

namespace EulerianGrid
open Finset SimpleGraph
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

private def witness : Finset V := univ \ ({0,7,14,21,28,35} : Finset V)
private def tag (x : V) : Bool := x∈({1,2,3,4,5,8,9,10,11,15,16,17,22,23,29,36,37,38,39,48,49,50,51} : Finset V)
private theorem witness_tag_edge : ∀ a b : V,a∈witness → b∈witness → G.Adj a b → tag a=tag b :=
  by
    intro a
    fin_cases a <;> decide +kernel
private theorem witness_fiber : ∀ z : Bool,(witness.filter fun x=>tag x=z).card≤23 :=
  by decide +kernel
private theorem witness_card : witness.card=46 := by decide +kernel

private theorem witness_splits : WellSplit witness := by
  intro u
  let J := G.induce (witness : Set V)
  have along {x y : witness} (h : J.Reachable x y) : tag x.val=tag y.val := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => rfl
    | cons e p ih =>
      exact (witness_tag_edge _ _ (Subtype.prop _) (Subtype.prop _) e).trans ih
  let B := witness.filter (fun x=>tag x=tag u.val)
  let f (v : {y : witness // J.Reachable u y}) : B :=
    ⟨v.val.val,mem_filter.mpr ⟨v.val.prop,(along v.prop).symm⟩⟩
  have inj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : B=>x.val) e
  have cap := Nat.card_le_card_of_injective f inj
  rw [show Nat.card B=B.card by rw [Nat.card_eq_fintype_card,Fintype.card_coe]] at cap
  have endB : B.card≤23 := witness_fiber (tag u.val)
  rw [witness_card]
  exact cap.trans endB


theorem splitting_le_six : splitting≤6 := by
  apply Nat.sInf_le
  exact ⟨{0,7,14,21,28,35},by decide +kernel,witness_splits⟩

theorem splitting_interval : 5≤splitting ∧ splitting≤6 :=
  ⟨splitting_ge_five,splitting_le_six⟩

theorem normalized1843_false :
    G.Connected ∧ (∀ v : V,Even (G.degree v)) ∧
      CubicAttachment.PlanarTheorem.HasIndependentEdgeDrawing G ∧
      ¬splitting≤G.minDegree+2 := by
  have corner : G.degree (0 : V)=2 := by decide +kernel
  have d := G.minDegree_le_degree (0 : V)
  refine ⟨connected,even_degree,planar,?_⟩
  have s := splitting_ge_five
  omega

#print axioms normalized1843_false
#print axioms splitting_interval

end EulerianGrid
