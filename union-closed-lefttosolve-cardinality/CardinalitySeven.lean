import CardinalitySix

namespace UnionClosedBoundary

open Finset
variable {V : Type*} [DecidableEq V]

/-- On exactly seven elements, the total score proves the result if
every nonempty member has at least four elements. -/
theorem cardinalityWeighted_seven_no_triple (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hne : U.Nonempty) (hU : U.card = 7)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hshort : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let w : Finset V → ℤ := fun A => ∑ k ∈ U, contribution k A
  have wtop : w U = (U.card : ℤ) * U.card := by
    dsimp [w]
    simp [sum_contribution U U (Subset.rfl)]
  have wempty : w ∅ = -(U.card : ℤ) := by
    dsimp [w]
    simp [sum_contribution U ∅ (empty_subset U)]
  let L := insert U (F.filter (fun A => A = ∅))
  have hLF : L ⊆ F := by
    intro A ha
    rcases mem_insert.mp ha with rfl | ha
    · exact htop
    · exact (mem_filter.mp ha).1
  have hrest (A : Finset V) (ha : A ∈ F) (hnL : A ∉ L) : 0 ≤ w A := by
    have ne : A.Nonempty := by
      by_contra hn
      exact hnL (mem_insert_of_mem (mem_filter.mpr ⟨ha, not_nonempty_iff_eq_empty.mp hn⟩))
    have h3 := hshort A ha ne
    have hle : A.card ≤ 7 := hU ▸ card_le_card (hsub A ha)
    dsimp [w]
    rw [sum_contribution U A (hsub A ha)]
    rw [hU]
    rcases (show A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨ A.card = 7 by omega)
      with hj | hj | hj | hj <;> rw [hj] <;> decide
  have hj : 0 ≤ ∑ A ∈ L, w A := by
    have hh : U ∉ F.filter (fun A => A = ∅) := by simp [hne.ne_empty]
    rw [show L = insert U (F.filter (fun A => A = ∅)) by rfl,sum_insert hh,wtop]
    by_cases he : (∅ : Finset V) ∈ F
    · have ee : F.filter (fun A => A = ∅) = {∅} := by
        ext A; simp only [mem_filter,mem_singleton,and_iff_right_iff_imp]
        rintro rfl; exact he
      rw [ee,sum_singleton,wempty]
      rw [hU]
      decide
    · have ee : F.filter (fun A => A = ∅) = ∅ := by
        ext A
        simp only [mem_filter,notMem_empty,iff_false]
        rintro ⟨h,rfl⟩
        exact he h
      rw [ee,sum_empty,add_zero]
      rw [hU]
      decide
  have htotal : 0 ≤ ∑ A ∈ F, w A :=
    hj.trans (sum_le_sum_of_subset_of_nonneg hLF hrest)
  have hsum : 0 ≤ ∑ k ∈ U, score F k := by
    simp only [score,sum_comm (s := U) (t := F)]
    exact htotal
  by_contra h
  have hneg : ∀ k ∈ U, score F k < 0 := by
    intro k _
    exact lt_of_not_ge (fun hk => h ⟨k,(score_nonneg_iff F k).1 hk⟩)
  exact (not_lt_of_ge hsum) (sum_neg hneg hne)

#print axioms cardinalityWeighted_seven_no_triple


end UnionClosedBoundary
