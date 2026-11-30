import CardinalityDisjointFiveCredits
import CardinalityElevenRankCredit
import CardinalityElevenQuarticSharpUnions
import CardinalityTriplesParity

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 16000

private theorem proper_inter_card {A C : Finset V} (eq : A.card=C.card) (ne : A≠C) :
    (A∩C).card < A.card := by
  by_contra! h
  have a := eq_of_subset_of_card_le (inter_subset_left : A∩C⊆A) h
  have c := eq_of_subset_of_card_le (inter_subset_right : A∩C⊆C) (eq ▸ h)
  exact ne (a.symm.trans c)

/-- On eleven points with at least ten ten-sets, exactly two disjoint five-sets
also suffice. Each small member contained in one five-set pays for itself
by union with the other five-set. The remaining triples and quartics pack. -/
theorem cardinalityWeighted_eleven_ten_coatoms_disjoint_two_fives
    (F : Finset (Finset V)) (U B C : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ D∈F, A∪D∈F)
    (all : 10≤(F.filter (fun A => A.card=10)).card)
    (two : F.filter (fun A => A.card=5) = {B,C}) (d : Disjoint B C) :
    ∃ x : V, (∑ A ∈ F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A ∈ F.filter (fun A => x∈A), A.card := by
  classical
  by_cases hsmall : ∃ A ∈ F, A.Nonempty ∧ A.card ≤ 2
  · obtain ⟨A,hA,hAN,h2⟩ := hsmall
    have pos := card_pos.mpr hAN
    rcases (show A.card=1 ∨ A.card=2 by omega) with e|e
    · obtain ⟨a,rfl⟩ := card_eq_one.mp e
      apply cardinalityWeighted_toggle F {a} a hA (by simp) hu
      intro D hD
      simpa using (mem_filter.mp hD).2
    · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp e
      exact cardinalityWeighted_of_pair F ab hA hu
  have hmin (A : Finset V) (ha : A∈F) (hn : A.Nonempty) : 3≤A.card := by
    by_contra! h
    exact hsmall ⟨A,ha,hn,by omega⟩
  have bP : B∈F.filter (fun A => A.card=5) := by rw [two]; simp
  have cP : C∈F.filter (fun A => A.card=5) := by rw [two]; simp
  obtain ⟨bF,b5⟩ := mem_filter.mp bP
  obtain ⟨cF,c5⟩ := mem_filter.mp cP
  have cls (A : Finset V) (aF : A∈F) (a5 : A.card=5) : A=B∨A=C := by
    have z : A ∈ F.filter (fun D => D.card=5) := mem_filter.mpr ⟨aF,a5⟩
    rwa [two,mem_insert,mem_singleton] at z
  let I (r : ℕ) := F.filter fun A => A.card=r ∧ (A⊆B ∨ A⊆C)
  let O (r : ℕ) := F.filter fun A => A.card=r ∧ ¬(A⊆B ∨ A⊆C)
  have sep (r : ℕ) : F.filter (fun A => A.card=r) = I r∪O r := by
    ext A
    simp only [I, O, mem_filter, mem_union]
    tauto
  have upper (r : ℕ) : (F.filter (fun A => A.card=r)).card ≤ (I r).card+(O r).card := by
    rw [sep r]
    exact card_union_le _ _
  have credit8 : (I 3).card ≤ (F.filter (fun A => A.card=8)).card :=
    disjoint_five_inside_credit F B C bF cF b5 c5 d hu 3 (by decide)
  have credit9 : (I 4).card ≤ (F.filter (fun A => A.card=9)).card :=
    disjoint_five_inside_credit F B C bF cF b5 c5 d hu 4 (by decide)
  have avoid (r : ℕ) (A D : Finset V) (p : A∈O r) (q : D∈O r) :
      (A∪D).card≠5 := by
    obtain ⟨aF,_,aOut⟩ := mem_filter.mp p
    obtain ⟨dF,_,_⟩ := mem_filter.mp q
    intro w
    rcases cls _ (hu _ aF _ dF) w with h|h
    · exact aOut (Or.inl (h ▸ subset_union_left))
    · exact aOut (Or.inr (h ▸ subset_union_left))
  have trip : (O 3).card≤11 := by
    have b := card_of_odd_even_intersections_le U (O 3)
      (fun A hA => hsub _ (mem_filter.mp hA).1)
      (fun A hA => by rw [(mem_filter.mp hA).2.1])
      (by
        intro A aO D dO ne
        have a3 := (mem_filter.mp aO).2.1
        have d3 := (mem_filter.mp dO).2.1
        have k := proper_inter_card (a3.trans d3.symm) ne
        have t := card_union_add_card_inter A D
        have none := avoid 3 A D aO dO
        omega)
    exact b.trans_eq u11
  have pack (A : Finset V) (aO : A∈O 4) (D : Finset V) (dO : D∈O 4) (ne : A≠D) :
      (A∩D).card≤2 := by
    have a4 := (mem_filter.mp aO).2.1
    have d4 := (mem_filter.mp dO).2.1
    have k := proper_inter_card (a4.trans d4.symm) ne
    have t := card_union_add_card_inter A D
    have none := avoid 4 A D aO dO
    omega
  have bq := quartic_packing_credit (O 4) U
    (fun A hA => hsub _ (mem_filter.mp hA).1)
    (fun A hA => (mem_filter.mp hA).2.1) pack
  rw [u11,show Nat.choose 11 3=165 by decide] at bq
  have big := quartic_sharp_upper_unions_credit F (O 4) U
    (fun _ hA => (mem_filter.mp hA).1) u11
    (fun A hA => hsub A (mem_filter.mp hA).1)
    (fun A hA => (mem_filter.mp hA).2.1) pack hu
  have few : (F.filter (fun A => A.card=5)).card ≤ 2 := by
    rw [two]
    exact card_le_two
  have t3 := upper 3
  have t4 := upper 4
  apply cardinalityWeighted_eleven_rank_credit F U htop u11 hsub hmin
  by_cases q : (O 4).card≤38
  · omega
  · have strong : 780≤(O 4).card*((O 4).card-19) :=
      Nat.mul_le_mul (show 39≤(O 4).card by omega) (show 20≤(O 4).card-19 by omega)
    omega

#print axioms cardinalityWeighted_eleven_ten_coatoms_disjoint_two_fives
end UnionClosedBoundary
