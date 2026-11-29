import FourthDegree

namespace UnionClosedBoundary
open Finset

variable {V : Type*} [DecidableEq V]

/-- The cardinality-weighted inequality from MO 490051 for families
closed under intersections as well as unions. -/
theorem cardinalityWeighted_lattice (F : Finset (Finset V))
    (hne : ∃ A ∈ F, A.Nonempty)
    (hunion : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hinter : InterClosed F) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let FF := F.filter (fun S => S.Nonempty)
  have hn : FF.Nonempty := by
    obtain ⟨A,hA,ha⟩ := hne
    exact ⟨A,mem_filter.mpr ⟨hA,ha⟩⟩
  obtain ⟨B,hB,hmin⟩ := FF.exists_min_image (fun A => A.card) hn
  obtain ⟨k,hk⟩ := (mem_filter.mp hB).2
  have hBF : B ∈ F := (mem_filter.mp hB).1
  refine ⟨k,?_⟩
  have hd (A : Finset V) (hA : A ∈ F.filter (fun A => k ∉ A)) : Disjoint A B := by
    obtain ⟨hAF,hkA⟩ := mem_filter.mp hA
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hm := hmin (A ∩ B) (mem_filter.mpr
      ⟨hinter A hAF B hBF,⟨i,mem_inter.mpr ⟨hiA,hiB⟩⟩⟩)
    have eq : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right hm
    exact hkA (mem_inter.mp (eq.symm ▸ hk)).1
  let D := F.filter (fun A => k ∉ A)
  let E := F.filter (fun A => k ∈ A)
  let f := fun A : Finset V => A ∪ B
  have hsub : D.image f ⊆ E := by
    intro S hS
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨hunion A (mem_filter.mp hA).1 B hBF, mem_union_right A hk⟩
  have inj : Set.InjOn f D := by
    intro A hA A' hA' eq
    have recover (S : Finset V) (hs : Disjoint S B) : (S ∪ B) \ B = S := by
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

#print axioms cardinalityWeighted_lattice
end UnionClosedBoundary
