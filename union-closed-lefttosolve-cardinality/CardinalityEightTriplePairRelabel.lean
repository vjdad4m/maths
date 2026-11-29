import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import CardinalityEightTwoIntersectingTriples

namespace UnionClosedBoundary
open Finset

/-- Two triples with a one-point intersection can be marked as {0,1,2} and {0,3,4}. -/
theorem eight_mark_triple_pair (A B : Finset (Fin 8))
    (hA : A.card = 3) (hB : B.card = 3) (hI : (A ∩ B).card = 1) :
    ∃ e : Equiv.Perm (Fin 8),
      A.map e.toEmbedding = ({0,1,2} : Finset (Fin 8)) ∧
      B.map e.toEmbedding = ({0,3,4} : Finset (Fin 8)) := by
  obtain ⟨x,hx⟩ := card_eq_one.mp hI
  have hxA : x ∈ A := (mem_inter.mp (hx.symm ▸ mem_singleton_self x)).1
  have hxB : x ∈ B := (mem_inter.mp (hx.symm ▸ mem_singleton_self x)).2
  have sA := card_sdiff_add_card_inter A B
  have sB := card_sdiff_add_card_inter B A
  rw [inter_comm B A,hI,hB] at sB
  rw [hI,hA] at sA
  obtain ⟨a,b,hab,hAB⟩ := card_eq_two.mp (show (A \ B).card = 2 by omega)
  obtain ⟨c,d,hcd,hBA⟩ := card_eq_two.mp (show (B \ A).card = 2 by omega)
  have haAB : a ∈ A \ B := hAB.symm ▸ mem_insert_self _ _
  have hbAB : b ∈ A \ B := hAB.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hcBA : c ∈ B \ A := hBA.symm ▸ mem_insert_self _ _
  have hdBA : d ∈ B \ A := hBA.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hxa : x ≠ a := fun h => (mem_sdiff.mp haAB).2 (h ▸ hxB)
  have hxb : x ≠ b := fun h => (mem_sdiff.mp hbAB).2 (h ▸ hxB)
  have hxc : x ≠ c := fun h => (mem_sdiff.mp hcBA).2 (h ▸ hxA)
  have hxd : x ≠ d := fun h => (mem_sdiff.mp hdBA).2 (h ▸ hxA)
  have hac : a ≠ c := fun h => (mem_sdiff.mp hcBA).2 (h ▸ (mem_sdiff.mp haAB).1)
  have had : a ≠ d := fun h => (mem_sdiff.mp hdBA).2 (h ▸ (mem_sdiff.mp haAB).1)
  have hbc : b ≠ c := fun h => (mem_sdiff.mp hcBA).2 (h ▸ (mem_sdiff.mp hbAB).1)
  have hbd : b ≠ d := fun h => (mem_sdiff.mp hdBA).2 (h ▸ (mem_sdiff.mp hbAB).1)
  let f : Fin 5 → Fin 8 := ![x,a,b,c,d]
  let g : Fin 5 → Fin 8 := fun i => ⟨i.val,by omega⟩
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [f,
        hxa.symm,hxb.symm,hxc.symm,hxd.symm,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
  have hg : Function.Injective g := fun i j h => Fin.ext (congrArg (fun k : Fin 8 => k.val) h)
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have ex : e x = 0 := he 0
  have ea : e a = 1 := he 1
  have eb : e b = 2 := he 2
  have ec : e c = 3 := he 3
  have ed : e d = 4 := he 4
  have eqA : A = {x,a,b} := by
    have hh := sdiff_union_inter A B
    rw [hAB,hx] at hh
    calc
      A = {a,b} ∪ {x} := hh.symm
      _ = {x,a,b} := by rw [union_comm,singleton_union]
  have eqB : B = {x,c,d} := by
    have hh := sdiff_union_inter B A
    rw [hBA,inter_comm B A,hx] at hh
    calc
      B = {c,d} ∪ {x} := hh.symm
      _ = {x,c,d} := by rw [union_comm,singleton_union]
  exact ⟨e,by simp [eqA,ex,ea,eb],by simp [eqB,ex,ec,ed]⟩

#print axioms eight_mark_triple_pair
end UnionClosedBoundary
