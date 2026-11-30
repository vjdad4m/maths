import CardinalityFourCoreArms
import CardinalityElevenRankCredit
import CardinalityElevenOuterQuarticBudget

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Six or more quintics with a common four-element core already force
the result on eleven points, with no density hypothesis on ten-sets. -/
theorem cardinalityWeighted_eleven_four_core_six_quintics
    (F : Finset (Finset V)) (U K : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (k4 : K.card=4) (kU : K⊆U)
    (many : 6≤(F.filter (fun A => A.card=5)).card)
    (core : ∀ A∈F,A.card=5 → K⊆A) :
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
  let I (r : ℕ) := F.filter (fun A => A.card=r ∧ insideQuintic F A)
  let O (r : ℕ) := F.filter (fun A => A.card=r ∧ ¬insideQuintic F A)
  let Q := F.filter (fun A => A.card=5)
  let P := Q.biUnion id \ K
  have up (r : ℕ) : (F.filter (fun A => A.card=r)).card≤(I r).card+(O r).card := by
    have e : F.filter (fun A => A.card=r)=I r∪O r := by
      ext A
      simp only [I,O,mem_union,mem_filter]
      tauto
    rw [e]
    exact card_union_le _ _
  obtain ⟨p7,qp,i4,i3,layers⟩ := four_core_arm_budget F U K u11 k4 kU hsub hu core
  change P.card≤7 at p7
  change Q.card≤P.card at qp
  change (I 4).card≤5 at i4
  change (I 3).card≤4+max 6 (2*P.card) at i3
  obtain ⟨o41,ou⟩ := eleven_outer_quartic_bounds F U u11 hsub hu
  change (O 4).card≤41 at o41
  change (O 4).card*((O 4).card-19) ≤
    8*(F.filter (fun A => A.card=7)).card+14*(F.filter (fun A => A.card=8)).card at ou
  have u3 := up 3
  have u4 := up 4
  have p6 : 6≤P.card := by
    change 6≤Q.card at many
    omega
  have maxp : max 6 (2*P.card)=2*P.card := max_eq_right (by omega)
  have six : 15≤(F.filter (fun A => A.card=6)).card :=
    (Nat.choose_le_choose 2 p6).trans (layers 2 (by decide))
  have seven : 20≤(F.filter (fun A => A.card=7)).card :=
    (Nat.choose_le_choose 3 p6).trans (layers 3 (by decide))
  have eight : 15≤(F.filter (fun A => A.card=8)).card :=
    (Nat.choose_le_choose 4 p6).trans (layers 4 (by decide))
  have nine : 6≤(F.filter (fun A => A.card=9)).card :=
    (Nat.choose_le_choose 5 p6).trans (layers 5 (by decide))
  have ot3 : (O 3).card≤11 := by
    have h := card_of_odd_even_intersections_le U (O 3)
      (fun A a => hsub A (mem_filter.mp a).1)
      (fun A a => by rw [(mem_filter.mp a).2.1])
      (by
        intro A a B b ne
        obtain ⟨af,a3,n⟩ := mem_filter.mp a
        obtain ⟨bf,b3,_⟩ := mem_filter.mp b
        have m : (A∩B).card<3 := by
          by_contra! k
          exact ne ((eq_of_subset_of_card_le (inter_subset_left : A∩B⊆A) (by omega)).symm.trans
            (eq_of_subset_of_card_le (inter_subset_right : A∩B⊆B) (by omega)))
        have t := card_union_add_card_inter A B
        by_contra! odd
        exact n ⟨A∪B,hu _ af _ bf,by omega,subset_union_left⟩)
    rwa [u11] at h
  apply cardinalityWeighted_eleven_rank_credit F U htop u11 hsub hmin
  change 23*(F.filter (fun A => A.card=3)).card+19*(F.filter (fun A => A.card=4)).card+
    11*Q.card≤_
  by_cases p7' : 7≤P.card
  · have n : 21≤(F.filter (fun A => A.card=9)).card :=
      (Nat.choose_le_choose 5 p7').trans (layers 5 (by decide))
    omega
  · by_cases q33 : (O 4).card≤31
    · omega
    · have hi : 32*((O 4).card-19)≤(O 4).card*((O 4).card-19) :=
        Nat.mul_le_mul_right _ (by omega)
      omega

#print axioms cardinalityWeighted_eleven_four_core_six_quintics
end UnionClosedBoundary
