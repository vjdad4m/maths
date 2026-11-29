import CardinalitySevenComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

private theorem singleton_generated (Q : Finset (Finset V))
    (hu : ∀ A ∈ Q, ∀ B ∈ Q, A ∪ B ∈ Q)
    (S : Finset V) (hn : S.Nonempty) (hs : ∀ v ∈ S, ({v} : Finset V) ∈ Q) : S ∈ Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert v S hv ih =>
    have hh : ({v} : Finset V) ∈ Q := hs _ (mem_insert_self _ _)
    by_cases he : S = ∅
    · simpa [he] using hh
    · have hS := ih (nonempty_iff_ne_empty.mpr he)
          (fun y hy => hs _ (mem_insert_of_mem hy))
      simpa only [singleton_union] using hu _ hh _ hS

/-- With no three-element shadow, at most two singletons and at most
three pairs are available on a six-point shadow support. -/
theorem twin_shadow_no_three (Q : Finset (Finset V)) (D : Finset V)
    (hD : D.card = 6) (hsub : ∀ A ∈ Q, A ⊆ D)
    (hu : ∀ A ∈ Q, ∀ B ∈ Q, A ∪ B ∈ Q) (h3 : ∀ A ∈ Q, A.card ≠ 3) :
    (Q.filter (fun A => A.card = 1)).card ≤ 2 ∧
    (Q.filter (fun A => A.card = 2)).card ≤ 3 := by
  classical
  let E := D.filter (fun v => ({v} : Finset V) ∈ Q)
  let S := Q.filter (fun A => A.card = 1)
  let P := Q.filter (fun A => A.card = 2)
  have hE : E.image (fun v => ({v} : Finset V)) = S := by
    ext A
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hv).2,card_singleton _⟩
    · intro h
      obtain ⟨ha,h1⟩ := mem_filter.mp h
      obtain ⟨v,rfl⟩ := card_eq_one.mp h1
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨hsub _ ha (mem_singleton_self _),ha⟩,rfl⟩
  have hES : S.card = E.card := by
    rw [← hE,card_image_of_injective _]
    intro u v h
    simpa using h
  have hS : S.card ≤ 2 := by
    rw [hES]
    by_contra! h
    obtain ⟨A,hAE,hAc⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    have hAQ := singleton_generated Q hu A (card_pos.mp (by omega))
      (fun v hv => (mem_filter.mp (hAE hv)).2)
    exact h3 A hAQ hAc
  have hpair : (P : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    obtain ⟨ha,ha2⟩ := mem_filter.mp hA
    obtain ⟨hb,hb2⟩ := mem_filter.mp hB
    have hab := card_union_add_card_inter A B
    have hNo := h3 _ (hu A ha B hb)
    have huh : (A ∪ B).card > 2 := by
      by_contra! h
      have ea : A = A ∪ B := eq_of_subset_of_card_le subset_union_left (by omega)
      have eb : B = A ∪ B := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hne (ea.trans eb.symm)
    have h0 : (A ∩ B).card = 0 := by omega
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0)
  have hl : P.biUnion id ⊆ D := by
    intro x hx
    obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
    exact hsub A (mem_filter.mp hA).1 hxA
  have hP := card_le_card hl
  rw [card_biUnion hpair,hD] at hP
  have he : ∑ A ∈ P, (id A).card = P.card * 2 := by
    calc
      _ = ∑ _A ∈ P, 2 := sum_congr rfl (fun A hA => (mem_filter.mp hA).2)
      _ = _ := by simp
  rw [he] at hP
  exact ⟨hS,by change P.card ≤ 3; omega⟩

#print axioms twin_shadow_no_three
end UnionClosedBoundary
