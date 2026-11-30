import CardinalityNineBlockLabels
import Mathlib.Data.Fintype.Prod

namespace UnionClosedBoundary
open Finset NineMask
variable {V : Type*} [DecidableEq V]

/-- An arbitrary finite indexing type can be used for the disjoint relabeling
lemma by transporting its blocks along an equivalence with a natural range. -/
theorem encode_nine_generic_mark_blocks
    {I : Type*} [Fintype I] (U : Finset V) (hU : U.card = 9)
    (P : I → Finset V) (B : I → Finset (Fin 9))
    (sub : ∀ i, P i ⊆ U) (same : ∀ i, (P i).card = (B i).card)
    (dis₁ : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (dis₂ : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ x < 512, ∃ A ⊆ U, enc A = x) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A B, enc (A ∩ B) = enc A &&& enc B) ∧
      (∀ i, enc (P i) = bits (B i)) := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨f,hf,rank,surj,join,inj,inter,mark,_⟩ := encode_nine_mark_blocks U hU
    (fun i => P (e.symm i)) (fun i => B (e.symm i))
    (fun i => sub (e.symm i)) (fun i => same (e.symm i))
    (fun i j h => dis₁ _ _ (fun e' => h (e.symm.injective e')))
    (fun i j h => dis₂ _ _ (fun e' => h (e.symm.injective e')))
  refine ⟨f,hf,rank,surj,join,inj,inter,?_⟩
  intro i
  simpa using mark (e i)

/-- Relabel a collection of disjoint regions and their marked subregions.
Relabeling each marked/complement pair independently preserves all
intersections and unions, and lets markers occupy a fixed prefix. -/
theorem encode_nine_regions_and_marks
    {I : Type*} [Fintype I] (U X : Finset V) (hU : U.card = 9)
    (A : I → Finset V) (B C : I → Finset (Fin 9))
    (au : ∀ i, A i ⊆ U)
    (ad : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (bd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (cb : ∀ i, C i ⊆ B i)
    (sizes : ∀ i, (A i).card = (B i).card)
    (marks : ∀ i, (A i ∩ X).card = (C i).card) :
    ∃ enc : Finset V → ℕ,
      (∀ A, enc A < 512) ∧
      (∀ A ⊆ U, width (enc A) = A.card) ∧
      (∀ x < 512, ∃ A ⊆ U, enc A = x) ∧
      (∀ A B, enc (A ∪ B) = enc A ||| enc B) ∧
      (∀ A ⊆ U, ∀ B ⊆ U, enc A = enc B → A = B) ∧
      (∀ A B, enc (A ∩ B) = enc A &&& enc B) ∧
      (∀ i, enc (A i) = bits (B i)) ∧
      (∀ i, enc (A i ∩ X) = bits (C i)) := by
  classical
  let P (ib : I × Bool) : Finset V :=
    if ib.2 then A ib.1 ∩ X else A ib.1 \ X
  let Q (ib : I × Bool) : Finset (Fin 9) :=
    if ib.2 then C ib.1 else B ib.1 \ C ib.1
  have ps (i : I) (b : Bool) : P (i,b) ⊆ A i := by
    cases b
    · exact sdiff_subset
    · exact inter_subset_left
  have qs (i : I) (b : Bool) : Q (i,b) ⊆ B i := by
    cases b
    · exact sdiff_subset
    · exact cb i
  have pd (l r : I × Bool) (hne : l ≠ r) : Disjoint (P l) (P r) := by
    rcases l with ⟨i,b⟩
    rcases r with ⟨j,c⟩
    by_cases e : i = j
    · subst j
      cases b <;> cases c
      all_goals try exact False.elim (hne rfl)
      · exact Finset.disjoint_left.mpr (fun x h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2)
      · exact Finset.disjoint_left.mpr (fun x h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2)
    · exact (ad i j e).mono (ps i b) (ps j c)
  have qd (l r : I × Bool) (hne : l ≠ r) : Disjoint (Q l) (Q r) := by
    rcases l with ⟨i,b⟩
    rcases r with ⟨j,c⟩
    by_cases e : i = j
    · subst j
      cases b <;> cases c
      all_goals try exact False.elim (hne rfl)
      · exact Finset.disjoint_left.mpr (fun x h h' => (mem_sdiff.mp h).2 h')
      · exact Finset.disjoint_left.mpr (fun x h h' => (mem_sdiff.mp h').2 h)
    · exact (bd i j e).mono (qs i b) (qs j c)
  have cards (ib : I × Bool) : (P ib).card = (Q ib).card := by
    rcases ib with ⟨i,b⟩
    cases b
    · change (A i \ X).card = (B i \ C i).card
      have e : A i \ X = A i \ (A i ∩ X) := by ext x; simp
      rw [e,card_sdiff_of_subset inter_subset_left,card_sdiff_of_subset (cb i),sizes i,marks i]
    · exact marks i
  obtain ⟨enc,lim,rank,surj,join,inj,inter,block⟩ := encode_nine_generic_mark_blocks
    U hU P Q (fun ⟨i,b⟩ => (ps i b).trans (au i)) cards pd qd
  refine ⟨enc,lim,rank,surj,join,inj,inter,?_,fun i => block (i,true)⟩
  intro i
  have a : A i = (A i \ X) ∪ (A i ∩ X) := by ext x; simp; tauto
  have b : (B i \ C i) ∪ C i = B i := sdiff_union_of_subset (cb i)
  have lo : enc (A i \ X) = bits (B i \ C i) := block (i,false)
  have hi : enc (A i ∩ X) = bits (C i) := block (i,true)
  rw [a,join,lo,hi,← bits_union,b]

#print axioms encode_nine_regions_and_marks
end UnionClosedBoundary
