import CardinalityTenUniqueFiveBounds
import CardinalityTenRankCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- All ten nine-sets and exactly one five-set suffice. The proof uses
an elementary parity bound on triples, a quartic incidence bound, and
a direct weighted average. No search certificate is used. -/
theorem cardinalityWeighted_ten_all_coatoms_unique_five
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (hcount : (F.filter (fun A => A.card=9)).card=10)
    (oneFive : (F.filter (fun A => A.card=5)).card=1) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A∈F) (hn : A.Nonempty) : 3≤A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  obtain ⟨B,q⟩ := card_eq_one.mp oneFive
  have b : B ∈ F.filter (fun A => A.card=5) := by simp [q]
  have b5 := (mem_filter.mp b).2
  have uniq (A : Finset V) (aF : A∈F) (a5 : A.card=5) : A=B := by
    have m : A∈F.filter (fun A => A.card=5) := mem_filter.mpr ⟨aF,a5⟩
    rw [q] at m
    exact mem_singleton.mp m
  have h3 := triples_le_sixteen_of_unique_five F U B u10 b5 hsub hu uniq
  have h4 := fours_le_thirtytwo_of_unique_five F U B u10 hsub hu uniq
  apply cardinalityWeighted_ten_rank_credit F U htop u10 hsub hmin
  omega

#print axioms cardinalityWeighted_ten_all_coatoms_unique_five


/-- Without any five-set, even eight nine-element members are enough.
All triples form an odd/even-intersection family, so there are at most ten. -/
theorem cardinalityWeighted_ten_no_five_eight_nines
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u10 : U.card=10)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (nines : 8≤(F.filter (fun A => A.card=9)).card)
    (noFive : ∀ A∈F, A.card≠5) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro B hB
      simpa using (mem_filter.mp hB).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A∈F) (hn : A.Nonempty) : 3≤A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  let T := F.filter (fun A => A.card=3)
  have h3 := card_of_odd_even_intersections_le U T
    (fun A hA => hsub A (mem_filter.mp hA).1)
    (fun A hA => by rw [(mem_filter.mp hA).2]) (by
      intro A aT C cT ne
      obtain ⟨aF,a3⟩ := mem_filter.mp aT
      obtain ⟨cF,c3⟩ := mem_filter.mp cT
      have k : (A∩C).card<3 := by
        by_contra! h
        have eqA := eq_of_subset_of_card_le (inter_subset_left : A∩C⊆A) (by omega)
        have eqC := eq_of_subset_of_card_le (inter_subset_right : A∩C⊆C) (by omega)
        exact ne (eqA.symm.trans eqC)
      have u := card_union_add_card_inter A C
      by_contra! odd
      exact noFive _ (hu _ aF _ cF) (by omega))
  change (F.filter (fun A => A.card=3)).card≤U.card at h3
  have h4 := fours_le_thirtytwo_of_unique_five F U ∅ u10 hsub hu
    (fun A aF a5 => False.elim (noFive A aF a5))
  have h5 : F.filter (fun A => A.card=5) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro A m
    exact noFive A (mem_filter.mp m).1 (mem_filter.mp m).2
  apply cardinalityWeighted_ten_rank_credit F U htop u10 hsub hmin
  rw [h5,card_empty]
  omega

#print axioms cardinalityWeighted_ten_no_five_eight_nines
end UnionClosedBoundary
