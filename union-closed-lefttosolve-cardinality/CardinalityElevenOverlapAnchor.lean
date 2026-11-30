import CardinalityElevenOverlapTransport
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary.FiniteMask
open Finset

/-- Realize the normalized overlapping pair for any two triples with
a one-element intersection, without choosing an ordering of the ground set. -/
theorem exists_overlap_anchor {V : Type*} [DecidableEq V]
    (B C : Finset V) (b3 : B.card=3) (c3 : C.card=3) (bc : (B∩C).card=1) :
    ∃ p : Fin 5 ↪ V, overlapLeft.map p=B ∧ overlapRight.map p=C := by
  classical
  obtain ⟨o,int⟩ := card_eq_one.mp bc
  have h : o∈B∩C := by rw [int]; simp
  obtain ⟨bO,cO⟩ := mem_inter.mp h
  have dB : (B\C).card=2 := by
    rw [card_sdiff,inter_comm C B,bc,b3]
  have dC : (C\B).card=2 := by
    rw [card_sdiff,bc,c3]
  obtain ⟨a,b,ab,diffB⟩ := card_eq_two.mp dB
  obtain ⟨c,d,cd,diffC⟩ := card_eq_two.mp dC
  have qa : a∈B\C := by rw [diffB]; simp
  have qb : b∈B\C := by rw [diffB]; simp
  have qc : c∈C\B := by rw [diffC]; simp
  have qd : d∈C\B := by rw [diffC]; simp
  obtain ⟨aB,naC⟩ := mem_sdiff.mp qa
  obtain ⟨bB,nbC⟩ := mem_sdiff.mp qb
  obtain ⟨cC,ncB⟩ := mem_sdiff.mp qc
  obtain ⟨dC,ndB⟩ := mem_sdiff.mp qd
  have oa : o≠a := by intro e; exact naC (e ▸ cO)
  have ob : o≠b := by intro e; exact nbC (e ▸ cO)
  have oc : o≠c := by intro e; exact ncB (e ▸ bO)
  have od : o≠d := by intro e; exact ndB (e ▸ bO)
  have ac : a≠c := by intro e; exact naC (e.symm ▸ cC)
  have ad : a≠d := by intro e; exact naC (e.symm ▸ dC)
  have bc' : b≠c := by intro e; exact nbC (e.symm ▸ cC)
  have bd : b≠d := by intro e; exact nbC (e.symm ▸ dC)
  let p : Fin 5 ↪ V := ⟨![o,a,b,c,d],by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩
  have l : overlapLeft.map p=({o,a,b}:Finset V) := by
    simp only [overlapLeft,map_insert,map_singleton]
    rfl
  have r : overlapRight.map p=({o,c,d}:Finset V) := by
    simp only [overlapRight,map_insert,map_singleton]
    rfl
  refine ⟨p,?_,?_⟩
  · rw [l]
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · simp [b3,oa,ob,ab]
  · rw [r]
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl <;> assumption
    · simp [c3,oc,od,cd]

#print axioms exists_overlap_anchor
end UnionClosedBoundary.FiniteMask
