import OMAReductions.R_mo_490051_R1

open Finset

theorem OMA.solution : OMA.R_mo_490051_R1.H1 := by
  classical
  intro n F _ _ hunion htoggle
  obtain ⟨B,hBF,k,hk,ht⟩ := htoggle
  refine ⟨k,?_⟩
  have hd (A : Finset (Fin n)) (hA : A ∈ F.filter (fun A => k ∉ A)) : Disjoint A B :=
    ht A (mem_filter.mp hA).1 (mem_filter.mp hA).2
  let D := F.filter (fun A => k ∉ A)
  let E := F.filter (fun A => k ∈ A)
  let f := fun A : Finset (Fin n) => A ∪ B
  have hsub : D.image f ⊆ E := by
    intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨hunion A (mem_filter.mp hA).1 B hBF, mem_union_right A hk⟩
  have inj : Set.InjOn f D := by
    intro A hA A' hA' eq
    have recover (S : Finset (Fin n)) (hs : Disjoint S B) : (S ∪ B) \ B = S := by
      ext i
      simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h | h,hnB⟩
        · exact h
        · exact False.elim (hnB h)
      · intro h
        exact ⟨Or.inl h,fun hb => Finset.disjoint_left.mp hs h hb⟩
    change A ∪ B = A' ∪ B at eq
    rw [← recover A (hd A hA),← recover A' (hd A' hA'),eq]
  change (∑ A ∈ D, (A.card + 1)) ≤ ∑ A ∈ E, A.card
  calc
    _ ≤ ∑ A ∈ D, (f A).card := by
      apply sum_le_sum
      intro A hA
      change A.card + 1 ≤ (A ∪ B).card
      rw [card_union_of_disjoint (hd A hA)]
      exact Nat.add_le_add_left (card_pos.mpr ⟨k,hk⟩) _
    _ = ∑ A ∈ D.image f, A.card := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset hsub

