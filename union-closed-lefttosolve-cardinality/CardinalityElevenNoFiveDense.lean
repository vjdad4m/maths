import CardinalityElevenRankCredit
import CardinalityTriplesParity
import CardinalityQuarticsTriplesQuintics

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The eleven-point no-five-set branch admits an elementary proof whenever
the upper layers supply the stated credit. In particular all eleven ten-sets
supply enough. -/
theorem cardinalityWeighted_eleven_no_five_large_layers
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (noFive : ∀ A∈F, A.card≠5)
    (credit : 1032 ≤ 110 +
      (F.filter (fun A => A.card=6)).card +
      17*(F.filter (fun A => A.card=7)).card +
      37*(F.filter (fun A => A.card=8)).card +
      61*(F.filter (fun A => A.card=9)).card +
      89*(F.filter (fun A => A.card=10)).card) :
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
        have ea := eq_of_subset_of_card_le (inter_subset_left : A∩C⊆A) (by omega)
        have ec := eq_of_subset_of_card_le (inter_subset_right : A∩C⊆C) (by omega)
        exact ne (ea.symm.trans ec)
      have u := card_union_add_card_inter A C
      by_contra! odd
      exact noFive _ (hu _ aF _ cF) (by omega))
  change (F.filter (fun A => A.card=3)).card≤U.card at h3
  have h5 : F.filter (fun A => A.card=5) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro A m
    exact noFive A (mem_filter.mp m).1 (mem_filter.mp m).2
  let Q := F.filter (fun A => A.card=4)
  let C := F.filter (fun A => A.card=5)
  have b4 := four_quartics_le_triples_plus_ten_quintics Q C U
    (fun A aQ => ⟨hsub _ (mem_filter.mp aQ).1,(mem_filter.mp aQ).2⟩)
    (fun A aC => ⟨hsub _ (mem_filter.mp aC).1,(mem_filter.mp aC).2⟩)
    (fun A aQ B bQ _ e => by
      obtain ⟨aF,a4⟩ := mem_filter.mp aQ
      obtain ⟨bF,b4⟩ := mem_filter.mp bQ
      have t := card_union_add_card_inter A B
      exact mem_filter.mpr ⟨hu _ aF _ bF,by omega⟩)
  have h4 : (F.filter (fun A => A.card=4)).card ≤ 41 := by
    change 4*(F.filter (fun A => A.card=4)).card ≤ U.card.choose 3 +
      10*(F.filter (fun A => A.card=5)).card at b4
    rw [u11,h5,card_empty,show Nat.choose 11 3=165 by decide] at b4
    omega
  apply cardinalityWeighted_eleven_rank_credit F U htop u11 hsub hmin
  rw [h5,card_empty]
  omega

theorem cardinalityWeighted_eleven_all_coatoms_no_five
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (all : (F.filter (fun A => A.card=10)).card=11)
    (noFive : ∀ A∈F, A.card≠5) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card :=
  cardinalityWeighted_eleven_no_five_large_layers F U htop u11 hsub hu noFive (by omega)

#print axioms cardinalityWeighted_eleven_all_coatoms_no_five
end UnionClosedBoundary
