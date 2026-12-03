import DagSeparatedSinkCorollaries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
open DagPathSquare DagUniversal DagDegreeDeck DagSourceLayer DagTwoTails DagLeafTails
open DagSeparatedSink DagSeparatedSinkCorollaries

namespace DagSinkBudget

def critical (G : Graph n) : Finset (Fin n) :=
  univ.filter (fun a=>∃ b,outdeg G b+1=outdeg G a)

def sinkTargets (G : Graph n) (a : Fin n) : Finset (Fin n) :=
  (Recv G).filter (fun p=>G a p=true)

def activeSinks (G : Graph n) : Finset (Fin n) :=
  (Recv G).filter (fun p=>∃ a,G a p=true)

def obstructionBudget (G : Graph n) : ℕ :=
  ∑ a∈critical G,(sinkTargets G a).card

private theorem target_card_le {G : Graph n} (gl : Loopless G) (a : Fin n) :
    (sinkTargets G a).card≤outdeg G a := by
  change _ ≤ (univ.filter (fun p=>p≠a ∧ G a p=true)).card
  apply card_le_card
  intro p hp
  have ep := (mem_filter.mp hp).2
  have npa : p≠a := by
    intro e
    subst p
    have := gl a
    simp_all
  exact mem_filter.mpr ⟨mem_univ _,npa,ep⟩

theorem exists_separated_active_sink {G : Graph n}
    (budget : obstructionBudget G<(activeSinks G).card) :
    ∃ p∈activeSinks G,SeparatedSink G p := by
  classical
  let bad := (critical G).biUnion (sinkTargets G)
  have size : bad.card≤obstructionBudget G := card_biUnion_le
  have ex : ∃ p∈activeSinks G,p∉bad := by
    by_contra! h
    have le := card_le_card h
    omega
  obtain ⟨p,hp,good⟩ := ex
  refine ⟨p,hp,⟨(mem_filter.mp hp).1,?_⟩⟩
  intro a b ea _ eq
  have hc : a∈critical G := mem_filter.mpr ⟨mem_univ _,b,eq⟩
  have ht : p∈sinkTargets G a := mem_filter.mpr ⟨(mem_filter.mp hp).1,ea⟩
  exact good (mem_biUnion.mpr ⟨a,hc,ht⟩)

theorem reconstruct_of_sink_budget {G H : Graph (n+1)} (hn : 3≤n)
    (deck : SameDeck G H) (acyc : WellFounded (fun a b=>G a b=true))
    (budget : obstructionBudget G < (activeSinks G).card) : Iso G H := by
  obtain ⟨p,_,sep⟩ := exists_separated_active_sink budget
  exact reconstruct_dag hn deck acyc sep

private theorem budget_le_ones {G : Graph n} (gl : Loopless G)
    (gap : ∀ a b,0<outdeg G b → outdeg G b+1≠outdeg G a) :
    obstructionBudget G≤(univ.filter (fun a=>outdeg G a=1)).card := by
  classical
  have hc (a : Fin n) (ha : a∈critical G) : outdeg G a=1 := by
    obtain ⟨b,hb⟩ := (mem_filter.mp ha).2
    have zero : outdeg G b=0 := by
      by_contra nz
      exact gap a b (by omega) hb
    omega
  have small : critical G⊆univ.filter (fun a=>outdeg G a=1) :=
    fun a ha=>mem_filter.mpr ⟨mem_univ _,hc a ha⟩
  calc
    obstructionBudget G ≤ ∑ a∈critical G,1 := by
      apply sum_le_sum
      intro a ha
      simpa only [hc a ha] using target_card_le gl a
    _ = (critical G).card := by simp
    _ ≤ _ := card_le_card small

/-- Degree one is permitted arbitrarily often provided that the number of
sinks with incoming arcs exceeds its multiplicity and positive degrees do not
occur consecutively. No height restriction. -/
theorem reconstruct_many_sinks {G H : Graph (n+1)} (hn : 3≤n)
    (deck : SameDeck G H) (acyc : WellFounded (fun a b=>G a b=true))
    (gap : ∀ a b,0<outdeg G b → outdeg G b+1≠outdeg G a)
    (count : (univ.filter (fun a=>outdeg G a=1)).card < (activeSinks G).card) : Iso G H := by
  have gl : Loopless G := fun a=>Bool.eq_false_iff.mpr (fun e=>acyc.irrefl.irrefl a e)
  exact reconstruct_of_sink_budget hn deck acyc ((budget_le_ones gl gap).trans_lt count)

/-- The active-sink budget applies even with degrees 0,1,2,3 all present. -/
def exampleGraph : Graph 9 := fun a b=>decide
    ((a.val=0 ∧ b.val∈[2,3,6,7,8]) ∨ (a.val=1 ∧ b.val∈[2,3,4]) ∨
      (a.val=2 ∧ b.val∈[3,5]) ∨ (a.val=3 ∧ b.val=6))

private theorem example_forward : ∀ a b,exampleGraph a b=true → a.val<b.val := by decide
theorem example_acyclic : WellFounded (fun a b=>exampleGraph a b=true) := by
  apply Subrelation.wf _ (measure (fun a : Fin 9=>a.val)).wf
  intro a b e
  have h := example_forward a b e
  exact h

theorem example_budget : obstructionBudget exampleGraph=3 ∧ (activeSinks exampleGraph).card=5 := by
  decide

theorem example_consecutive : outdeg exampleGraph 3=1 ∧ outdeg exampleGraph 2=2 ∧
    outdeg exampleGraph 1=3 := by decide

theorem example_height : exampleGraph 1 2=true ∧ exampleGraph 2 3=true ∧
    exampleGraph 3 6=true := by decide

theorem example_reconstruct {H : Graph 9} (deck : SameDeck exampleGraph H) :
    Iso exampleGraph H :=
  reconstruct_of_sink_budget (by decide : 3≤8) deck example_acyclic (by
    rcases example_budget with ⟨a,b⟩
    rw [a,b]
    decide)

#print axioms example_reconstruct
#print axioms exists_separated_active_sink
#print axioms reconstruct_of_sink_budget
#print axioms reconstruct_many_sinks
end DagSinkBudget
