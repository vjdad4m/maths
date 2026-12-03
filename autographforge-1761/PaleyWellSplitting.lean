import PaleyPartition
import Mathlib.SetTheory.Cardinal.Finite

namespace PaleySeventeen
open SimpleGraph Finset
set_option linter.unusedSectionVars false

/-- The reachable class of each retained vertex is its connected component.
GraphCalc uses the ceiling of half the number of retained vertices. -/
def WellSplit (T : Finset V) : Prop :=
  ∀ x : T,Nat.card {y : T // (G.induce (T : Set V)).Reachable x y}≤(T.card+1)/2

private theorem well_small (T : Finset V) (good : WellSplit T) : T.card≤5 := by
  classical
  by_contra! bad
  let J := G.induce (T : Set V)
  let f : T→J.ConnectedComponent := J.connectedComponentMk
  have adj (u v : T) (e : G.Adj u.val v.val) : f u=f v :=
    ConnectedComponent.connectedComponentMk_eq_of_adj (G:=J) e
  have cap (u : T) : (fiber f (f u)).card≤(T.card+1)/2 := by
    have h : Nat.card (fiber f (f u))=Nat.card {v : T // J.Reachable u v} := by
      apply Nat.card_congr
      apply Equiv.subtypeEquivRight
      intro v
      simp only [fiber,mem_filter,mem_univ,true_and,f,ConnectedComponent.eq]
      exact ⟨Reachable.symm,Reachable.symm⟩
    rw [Nat.card_eq_fintype_card,Fintype.card_coe] at h
    rw [h]
    exact good u
  exact no_balanced_partition f (by omega) adj cap

private def witness : Finset V := {5,6,11,12,16}
private def tag (x : V) : Bool := x.val=5 || x.val=6
private theorem witness_tag_edge : ∀ a b : V,a∈witness → b∈witness → G.Adj a b → tag a=tag b :=
  by decide +kernel
private theorem witness_fiber : ∀ z : Bool,(witness.filter fun x=>tag x=z).card≤3 :=
  by decide +kernel
private theorem witness_card : witness.card=5 := by decide +kernel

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
  have endB : B.card≤3 := witness_fiber (tag u.val)
  rw [witness_card]
  exact cap.trans endB

noncomputable def splitting : ℕ := sInf {k | ∃ S : Finset V,S.card=k ∧ WellSplit (univ \ S)}

theorem splitting_twelve : splitting=12 := by
  let S := (univ : Finset V) \ witness
  have so : S.card=12 := by decide +kernel
  have ret : univ \ S=witness := by ext x; simp [S]
  have exist : (12:ℕ)∈{k | ∃ S : Finset V,S.card=k ∧ WellSplit (univ \ S)} :=
    ⟨S,so,ret.symm ▸ witness_splits⟩
  apply le_antisymm (Nat.sInf_le exist)
  have good := Nat.sInf_mem (show {k | ∃ S : Finset V,S.card=k ∧ WellSplit (univ \ S)}.Nonempty from ⟨12,exist⟩)
  obtain ⟨D,Dsz,spl⟩ := good
  have four := well_small (univ \ D) spl
  have eq := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ,Fintype.card_fin] at eq
  change D.card=splitting at Dsz
  change 12≤splitting
  omega

theorem normalized1761_false : G.Connected ∧ G.cliqueNum≤3 ∧ ¬splitting≤2*G.indepNum := by
  refine ⟨connected,clique_le_three,?_⟩
  rw [splitting_twelve,independence_three]
  decide

#print axioms splitting_twelve
#print axioms normalized1761_false
end PaleySeventeen
