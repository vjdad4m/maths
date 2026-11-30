import CardinalityEightOneSevenBoard
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary
open Finset EightOneSeven

/-- Relabel the two missing pairs of two distinct sextics. The two possible
intersection types become (63,95) and (63,207), respectively. -/
theorem mark_two_sextics (D E : Finset (Fin 8)) (hD : D.card = 6)
    (hE : E.card = 6) (hne : D ≠ E) :
    ∃ e : Equiv.Perm (Fin 8),
      bits (D.map e.toEmbedding) = 63 ∧
      (bits (E.map e.toEmbedding) = 95 ∨ bits (E.map e.toEmbedding) = 207) := by
  classical
  let O := (univ : Finset (Fin 8)) \ D
  let P := (univ : Finset (Fin 8)) \ E
  have hO : O.card = 2 := by rw [card_sdiff_of_subset (subset_univ D),card_univ,hD]; rfl
  have hP : P.card = 2 := by rw [card_sdiff_of_subset (subset_univ E),card_univ,hE]; rfl
  have heq8 : D = univ \ O := by ext z; simp [O]
  have heq9 : E = univ \ P := by ext z; simp [P]
  have hon : O ≠ P := fun h => hne (heq8.trans (h ▸ heq9.symm))
  have finish (e : Equiv.Perm (Fin 8))
      (hd : O.map e.toEmbedding = {6,7})
      (he : P.map e.toEmbedding = {5,7} ∨ P.map e.toEmbedding = {4,5}) :
      bits (D.map e.toEmbedding) = 63 ∧
      (bits (E.map e.toEmbedding) = 95 ∨ bits (E.map e.toEmbedding) = 207) := by
    have comm (A B : Finset (Fin 8)) : (A \ B).map e.toEmbedding =
        A.map e.toEmbedding \ B.map e.toEmbedding := by
      ext t
      obtain ⟨x,rfl⟩ := e.surjective t
      simp
    have mapU : (univ : Finset (Fin 8)).map e.toEmbedding = univ := by
      ext t
      obtain ⟨x,rfl⟩ := e.surjective t
      simp
    have eqD : D.map e.toEmbedding = univ \ {6,7} := by rw [heq8,comm,mapU,hd]
    have eqE : E.map e.toEmbedding = univ \ P.map e.toEmbedding := by rw [heq9,comm,mapU]
    refine ⟨by rw [eqD]; decide +kernel,?_⟩
    rw [eqE]
    rcases he with h|h
    · rw [h]; exact Or.inl (by decide +kernel)
    · rw [h]; exact Or.inr (by decide +kernel)
  by_cases hdis : Disjoint O P
  · obtain ⟨a,b,hab,ha⟩ := card_eq_two.mp hO
    obtain ⟨c,d,hcd,hc⟩ := card_eq_two.mp hP
    have haO : a ∈ O := ha.symm ▸ mem_insert_self _ _
    have hbO : b ∈ O := ha.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hcP : c ∈ P := hc.symm ▸ mem_insert_self _ _
    have hdP : d ∈ P := hc.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hac : a ≠ c := fun h => Finset.disjoint_left.mp hdis haO (h.symm ▸ hcP)
    have had : a ≠ d := fun h => Finset.disjoint_left.mp hdis haO (h.symm ▸ hdP)
    have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hdis hbO (h.symm ▸ hcP)
    have hbd : b ≠ d := fun h => Finset.disjoint_left.mp hdis hbO (h.symm ▸ hdP)
    let f : Fin 4 → Fin 8 := ![a,b,c,d]
    let g : Fin 4 → Fin 8 := ![6,7,4,5]
    have hf : Function.Injective f := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [f,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
    have hg : Function.Injective g := by decide +kernel
    obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    have ea : e a = 6 := he 0
    have eb : e b = 7 := he 1
    have ec : e c = 4 := he 2
    have ed : e d = 5 := he 3
    exact ⟨e,finish e (by simp [ha,ea,eb]) (Or.inr (by simp [hc,ec,ed]))⟩
  · have hcap := card_le_card (inter_subset_left : O ∩ P ⊆ O)
    have hx0 : (O ∩ P).card ≠ 0 := fun h => hdis (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h))
    have hx2 : (O ∩ P).card ≠ 2 := fun h =>
      hon ((eq_of_subset_of_card_le inter_subset_left (by omega : O.card ≤ (O ∩ P).card)).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by omega : P.card ≤ (O ∩ P).card)))
    obtain ⟨r,hr⟩ := card_eq_one.mp (by omega : (O ∩ P).card = 1)
    have hO' := card_sdiff_add_card_inter O P
    have hP' := card_sdiff_add_card_inter P O
    rw [hr,card_singleton] at hO'
    rw [inter_comm,hr,card_singleton] at hP'
    obtain ⟨a,ha⟩ := card_eq_one.mp (by omega : (O \ P).card = 1)
    obtain ⟨b,hb⟩ := card_eq_one.mp (by omega : (P \ O).card = 1)
    have hrO := (mem_inter.mp (hr.symm ▸ mem_singleton_self r)).1
    have hrP := (mem_inter.mp (hr.symm ▸ mem_singleton_self r)).2
    have haOP := mem_sdiff.mp (ha.symm ▸ mem_singleton_self a)
    have hbPO := mem_sdiff.mp (hb.symm ▸ mem_singleton_self b)
    have har : a ≠ r := fun h => haOP.2 (h.symm ▸ hrP)
    have hbr : b ≠ r := fun h => hbPO.2 (h.symm ▸ hrO)
    have hab : a ≠ b := fun h => haOP.2 (h.symm ▸ hbPO.1)
    have ho : O = {a,r} := by
      have h := sdiff_union_inter O P
      rw [ha,hr,singleton_union] at h
      exact h.symm
    have hp : P = {b,r} := by
      have h := sdiff_union_inter P O
      rw [hb,inter_comm,hr,singleton_union] at h
      exact h.symm
    let f : Fin 3 → Fin 8 := ![a,b,r]
    let g : Fin 3 → Fin 8 := ![6,5,7]
    have hf : Function.Injective f := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [f,hab.symm,har.symm,hbr.symm]
    have hg : Function.Injective g := by decide +kernel
    obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    have ea : e a = 6 := he 0
    have eb : e b = 5 := he 1
    have er : e r = 7 := he 2
    exact ⟨e,finish e (by simp [ho,ea,er]) (Or.inl (by simp [hp,eb,er]))⟩

#print axioms mark_two_sextics
end UnionClosedBoundary
