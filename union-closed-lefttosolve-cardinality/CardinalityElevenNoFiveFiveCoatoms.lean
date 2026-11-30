import CardinalityElevenRankCredit
import CardinalityTriplesParity
import CardinalityElevenQuarticSharpUnions
import CardinalityElevenQuarticAllUnions
import CardinalityConstantIntersection

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- With no five-sets, five ten-sets already suffice on eleven points.
A large collection of four-sets forces many seven- and eight-set unions. -/
theorem cardinalityWeighted_eleven_no_five_five_coatoms
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (noFive : ∀ A∈F, A.card≠5)
    (credit : 5≤(F.filter (fun A => A.card=10)).card) :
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
  have pack (A : Finset V) (aQ : A∈Q) (B : Finset V) (bQ : B∈Q) (ne : A≠B) :
      (A∩B).card≤2 := by
    obtain ⟨aF,a4⟩ := mem_filter.mp aQ
    obtain ⟨bF,b4⟩ := mem_filter.mp bQ
    have eq : (A∩B).card<4 := by
      by_contra! h
      exact ne ((eq_of_subset_of_card_le (inter_subset_left : A∩B⊆A) (by omega)).symm.trans
        (eq_of_subset_of_card_le (inter_subset_right : A∩B⊆B) (by omega)))
    have u := card_union_add_card_inter A B
    by_contra! h
    exact noFive _ (hu _ aF _ bF) (by omega)
  have many := quartic_sharp_upper_unions_credit F Q U
    (fun A aQ => (mem_filter.mp aQ).1) u11
    (fun A aQ => hsub _ (mem_filter.mp aQ).1)
    (fun A aQ => (mem_filter.mp aQ).2) pack hu
  have all_pairs := quartic_sharp_all_unions_credit F Q
    (fun A aQ => (mem_filter.mp aQ).1)
    (fun A aQ => (mem_filter.mp aQ).2) pack hu
  apply cardinalityWeighted_eleven_rank_credit F U htop u11 hsub hmin
  rw [h5,card_empty]
  change 23*(F.filter (fun A => A.card=3)).card+19*Q.card+11*0 ≤ _
  by_cases small : Q.card≤15
  · omega
  by_cases mid : Q.card≤18
  · have lo : 240 ≤ Q.card*(Q.card-1) :=
      Nat.mul_le_mul (show 16≤Q.card by omega) (show 15≤Q.card-1 by omega)
    omega
  by_cases eq : Q.card=19
  · have upper : 1≤(F.filter (fun A => A.card=7)).card +
          (F.filter (fun A => A.card=8)).card := by
      by_contra! h
      have const (A : Finset V) (aQ : A∈Q) (B : Finset V) (bQ : B∈Q) (ne : A≠B) :
          (A∩B).card=2 := by
        obtain ⟨aF,a4⟩ := mem_filter.mp aQ
        obtain ⟨bF,b4⟩ := mem_filter.mp bQ
        have u := card_union_add_card_inter A B
        have sep := pack A aQ B bQ ne
        by_contra! h2
        rcases (show (A∪B).card=7 ∨ (A∪B).card=8 from by omega) with e|e
        · have b : 0<(F.filter (fun A => A.card=7)).card :=
            card_pos.mpr ⟨A∪B,mem_filter.mpr ⟨hu _ aF _ bF,e⟩⟩
          omega
        · have b : 0<(F.filter (fun A => A.card=8)).card :=
            card_pos.mpr ⟨A∪B,mem_filter.mpr ⟨hu _ aF _ bF,e⟩⟩
          omega
      have b := card_of_four_two_intersections_le_eighteen Q U u11
        (fun A aQ => hsub _ (mem_filter.mp aQ).1)
        (fun A aQ => (mem_filter.mp aQ).2) const
      omega
    rw [eq] at all_pairs
    norm_num at all_pairs
    omega
  · have loA : 19*Q.card≤Q.card*(Q.card-1) :=
      (by rw [Nat.mul_comm 19 Q.card]; exact Nat.mul_le_mul_left Q.card (by omega))
    have loH : 20*(Q.card-19)≤Q.card*(Q.card-19) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

#print axioms cardinalityWeighted_eleven_no_five_five_coatoms
end UnionClosedBoundary
