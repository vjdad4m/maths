import EulerianMinimumDegreeRows
import Mathlib.SetTheory.Cardinal.Finite

namespace MaximumMatchingAugment.EulerianMinimumDegreeRows.SubdividedClique
open SimpleGraph Finset
set_option linter.unusedSimpArgs false

def WellSplit (R : Finset V) : Prop :=
  ∀ x : R,Nat.card {y : R // (graph.induce (R : Set V)).Reachable x y}≤(R.card+1)/2

noncomputable def wellSplitting : ℕ := sInf
  {k | ∃ R : Finset V,WellSplit R ∧ Rᶜ.card=k}

private theorem full_core_links :
    ∀ a b : V,2≤a.val → a.val<11 → b≠11 → a≠b → graph.Adj a b := by decide

private theorem noncore_three :
    ∀ a : V, ¬(2≤a.val ∧ a.val<11) → a∈({0,1,11}:Finset V) := by decide

theorem balanced_at_most_three (R : Finset V) (ok : WellSplit R) : R.card≤3 := by
  by_contra! large
  have exists_center : ∃ a∈R,2≤a.val ∧ a.val<11 := by
    by_contra! none
    have rr : R⊆({0,1,11}:Finset V) := fun v h=>noncore_three v (fun hv=>(not_lt_of_ge (none v h hv.1)) hv.2)
    have h := card_le_card rr
    have s : ({0,1,11}:Finset V).card=3 := by decide
    omega
  obtain ⟨c,cm,c0,c1⟩ := exists_center
  let root : R := ⟨c,cm⟩
  let C := (R.erase 11 : Finset V)
  let J := graph.induce (R : Set V)
  have to_component (v : C) : ∃ y : R,y.val=v.val ∧ J.Reachable root y := by
    have e := mem_erase.mp v.prop
    let y : R := ⟨v.val,e.2⟩
    refine ⟨y,rfl,?_⟩
    by_cases h : c=v.val
    · have eq : root=y := Subtype.ext h
      rw [eq]
    · have q : J.Adj root y := full_core_links c v.val c0 c1 e.1 h
      exact q.reachable
  choose f fv fr using to_component
  let F (v : C) : {y : R // J.Reachable root y} := ⟨f v,fr v⟩
  have inj : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    have e := congrArg (fun w : {z : R // J.Reachable root z}=>w.val.val) he
    exact (fv x).symm.trans (e.trans (fv y))
  have b := Nat.card_le_card_of_injective F inj
  rw [Nat.card_eq_fintype_card (α:=C),Fintype.card_coe] at b
  have cap := ok root
  change Nat.card {y : R // J.Reachable root y}≤(R.card+1)/2 at cap
  have addC : R.card≤C.card+1 := by
    by_cases h : (11 : V)∈R
    · have p := card_pos.mpr ⟨_,h⟩
      simp only [C,card_erase_of_mem h]; omega
    · rw [show C=R from erase_eq_of_notMem h]
      omega
  omega

theorem split_lower : 9≤wellSplitting := by
  let Q : Set ℕ := {k | ∃ R : Finset V,WellSplit R ∧ Rᶜ.card=k}
  have nt : Q.Nonempty := ⟨_,∅,by intro v; exact (notMem_empty _ v.prop).elim,rfl⟩
  obtain ⟨R,ok,eq⟩ := Nat.sInf_mem (s:=Q) nt
  have b := balanced_at_most_three R ok
  have c := card_compl_add_card R
  rw [Fintype.card_fin] at c
  unfold wellSplitting
  change 9≤sInf Q
  omega

private def witness : Finset V := {2,3,11}
private def tag (v : witness) : Fin 2 := if v.val=3 then 1 else 0
private theorem preserve_class : ∀ a b : witness,
    (graph.induce (witness : Set V)).Adj a b → (a.val=11 ↔ b.val=11) := by decide
private theorem tag_inj_within_class : ∀ a b : witness,
    (a.val=11 ↔ b.val=11) → tag a=tag b → a=b := by decide
private theorem reachable_class (a b : witness)
    (r : (graph.induce (witness : Set V)).Reachable a b) : a.val=11 ↔ b.val=11 := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons h _ ih => exact (preserve_class _ _ h).trans ih

private theorem witness_balanced : WellSplit witness := by
  intro a
  let C := {b : witness // (graph.induce (witness : Set V)).Reachable a b}
  let f (b : C) := tag b.val
  have inj : Function.Injective f := by
    intro b c he
    apply Subtype.ext
    apply tag_inj_within_class
    · exact (reachable_class a b.val b.prop).symm.trans (reachable_class a c.val c.prop)
    · exact he
  have bound := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α:=Fin 2),Fintype.card_fin] at bound
  exact bound.trans (by decide)

theorem split_exact : wellSplitting=9 := by
  apply le_antisymm _ split_lower
  unfold wellSplitting
  exact Nat.sInf_le ⟨witness,witness_balanced,by decide⟩

#print axioms split_exact
theorem row5246_counterexample : graph.Connected ∧ (∀ v,Even (graph.degree v)) ∧
    4*graph.minDegree≤wellSplitting := by
  refine ⟨connected,even_degree,?_⟩
  rw [min_degree]
  have h := split_lower
  omega

#print axioms row5246_counterexample
end MaximumMatchingAugment.EulerianMinimumDegreeRows.SubdividedClique
