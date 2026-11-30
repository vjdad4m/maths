import CardinalityElevenRankCredit
import CardinalityElevenQuarticSharpUnions
import CardinalityElevenQuarticAllUnions
import CardinalityQuinticParity

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 16000

/-- A direct eleven-point result: at least eight ten-sets are present, and the family
has exactly one five-set. The dense quartic branch supplies larger unions. -/
theorem cardinalityWeighted_eleven_eight_coatoms_unique_five
    (F : Finset (Finset V)) (U : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (all : 8≤(F.filter (fun A => A.card=10)).card)
    (one : (F.filter (fun A => A.card=5)).card=1) :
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
  obtain ⟨B,q⟩ := card_eq_one.mp one
  have b : B ∈ F.filter (fun A => A.card=5) := by simp [q]
  have b5 := (mem_filter.mp b).2
  have uniq (A : Finset V) (aF : A∈F) (a5 : A.card=5) : A=B := by
    have m : A∈F.filter (fun A => A.card=5) := mem_filter.mpr ⟨aF,a5⟩
    rw [q] at m
    exact mem_singleton.mp m
  have ht := triples_le_ground_add_six_of_unique_five F U B b5 hsub hu uniq
  rw [u11] at ht
  let Q := F.filter (fun A => A.card=4)
  let C := F.filter (fun A => A.card=5)
  have b4 := four_quartics_le_triples_plus_ten_quintics Q C U
    (fun A aQ => ⟨hsub _ (mem_filter.mp aQ).1,(mem_filter.mp aQ).2⟩)
    (fun A aC => ⟨hsub _ (mem_filter.mp aC).1,(mem_filter.mp aC).2⟩)
    (fun A aQ D dQ _ e => by
      obtain ⟨aF,a4⟩ := mem_filter.mp aQ
      obtain ⟨dF,d4⟩ := mem_filter.mp dQ
      have t := card_union_add_card_inter A D
      exact mem_filter.mpr ⟨hu _ aF _ dF,by omega⟩)
  change 4*Q.card ≤ U.card.choose 3 + 10*(F.filter (fun A => A.card=5)).card at b4
  rw [u11,one,show Nat.choose 11 3=165 by decide] at b4
  have q43 : Q.card≤43 := by omega
  apply cardinalityWeighted_eleven_rank_credit F U htop u11 hsub hmin
  change 23*(F.filter (fun A => A.card=3)).card +19*Q.card +11*(F.filter (fun A => A.card=5)).card ≤
    110 + 1*(F.filter (fun A => A.card=6)).card +
    17*(F.filter (fun A => A.card=7)).card +
    37*(F.filter (fun A => A.card=8)).card +
    61*(F.filter (fun A => A.card=9)).card +
    89*(F.filter (fun A => A.card=10)).card
  let I := Q.filter (fun A => A⊆B)
  let O := Q.filter (fun A => ¬A⊆B)
  have eQ : O∪I=Q := by
    ext A
    simp [O,I,←and_or_left,or_comm]
    exact fun _ => em _
  have p5 : I.card≤5 := by
    have sub : I⊆B.powersetCard 4 := by
      intro A h
      exact mem_powersetCard.mpr ⟨(mem_filter.mp h).2,(mem_filter.mp (mem_filter.mp h).1).2⟩
    exact (card_le_card sub).trans (by rw [card_powersetCard,b5]; decide)
  have qo := card_union_le O I
  rw [eQ] at qo
  have pack : ∀ A∈O, ∀ D∈O, A≠D → (A∩D).card≤2 := by
    intro A aO D dO ne
    obtain ⟨aF,a4⟩ := mem_filter.mp (mem_filter.mp aO).1
    obtain ⟨dF,d4⟩ := mem_filter.mp (mem_filter.mp dO).1
    have ilt : (A∩D).card<4 := by
      by_contra! h
      have x := eq_of_subset_of_card_le (inter_subset_left : A∩D⊆A) (by omega)
      have y := eq_of_subset_of_card_le (inter_subset_right : A∩D⊆D) (by omega)
      exact ne (x.symm.trans y)
    have sum := card_union_add_card_inter A D
    by_contra! bad
    have five : (A∪D).card=5 := by omega
    have e := uniq _ (hu _ aF _ dF) five
    exact (mem_filter.mp aO).2 (e ▸ subset_union_left)
  have big := quartic_sharp_upper_unions_credit F O U
    (fun A aO => (mem_filter.mp (mem_filter.mp aO).1).1) u11
    (fun A aO => hsub _ (mem_filter.mp (mem_filter.mp aO).1).1)
    (fun A aO => (mem_filter.mp (mem_filter.mp aO).1).2) pack hu
  have count := quartic_sharp_all_unions_credit F O
    (fun A aO => (mem_filter.mp (mem_filter.mp aO).1).1)
    (fun A aO => (mem_filter.mp (mem_filter.mp aO).1).2) pack hu
  by_cases q22 : Q.card ≤ 22
  · omega
  by_cases q24 : Q.card ≤ 24
  · have m : 306≤O.card*(O.card-1) :=
      Nat.mul_le_mul (show 18≤O.card by omega) (show 17≤O.card-1 by omega)
    omega
  · have m : 19*O.card≤O.card*(O.card-1) := by
      rw [Nat.mul_comm 19 O.card]
      exact Nat.mul_le_mul_left O.card (by omega)
    have l : 20*(O.card-19)≤O.card*(O.card-19) := Nat.mul_le_mul_right _ (by omega)
    omega

#print axioms cardinalityWeighted_eleven_eight_coatoms_unique_five
end UnionClosedBoundary
