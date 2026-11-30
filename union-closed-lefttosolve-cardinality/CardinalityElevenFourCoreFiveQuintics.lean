import CardinalityFourCoreArms
import CardinalityElevenRankCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Five or more quintics sharing a four-element core reduce the
necessary ten-set count to eight on an eleven-point ground set. -/
theorem cardinalityWeighted_eleven_four_core_five_quintics
    (F : Finset (Finset V)) (U K : Finset V) (htop : U∈F) (u11 : U.card=11)
    (hsub : ∀ A∈F, A⊆U) (hu : ∀ A∈F, ∀ B∈F, A∪B∈F)
    (k4 : K.card=4) (kU : K⊆U)
    (upper : 8≤(F.filter (fun A => A.card=10)).card)
    (many : 5≤(F.filter (fun A => A.card=5)).card)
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
  obtain ⟨outside,improved⟩ := eleven_outer_quintic_budget F U u11 hsub hu
  change 23*(O 3).card+19*(O 4).card≤614+
    (8*(F.filter (fun A => A.card=7)).card+14*(F.filter (fun A => A.card=8)).card) at outside
  have u3 := up 3
  have u4 := up 4
  apply cardinalityWeighted_eleven_rank_credit F U htop u11 hsub hmin
  change 23*(F.filter (fun A => A.card=3)).card+19*(F.filter (fun A => A.card=4)).card+
    11*Q.card≤_
  by_cases e : ∃ A∈F, A.card=3 ∧ insideQuintic F A
  · have b := improved e
    change 23*(O 3).card+19*(O 4).card≤591+
      (8*(F.filter (fun A => A.card=7)).card+14*(F.filter (fun A => A.card=8)).card) at b
    have p5 : 5≤P.card := by change 5≤Q.card at many; omega
    have ix : max 6 (2*P.card)=2*P.card := max_eq_right (by omega)
    by_cases p6 : 6≤P.card
    · have six : 15≤(F.filter (fun A => A.card=6)).card :=
        (Nat.choose_le_choose 2 p6).trans (layers 2 (by decide))
      have seven : 20≤(F.filter (fun A => A.card=7)).card :=
        (Nat.choose_le_choose 3 p6).trans (layers 3 (by decide))
      have eight : 15≤(F.filter (fun A => A.card=8)).card :=
        (Nat.choose_le_choose 4 p6).trans (layers 4 (by decide))
      have nine : 6≤(F.filter (fun A => A.card=9)).card :=
        (Nat.choose_le_choose 5 p6).trans (layers 5 (by decide))
      omega
    · have six : 10≤(F.filter (fun A => A.card=6)).card :=
        (Nat.choose_le_choose 2 p5).trans (layers 2 (by decide))
      have seven : 10≤(F.filter (fun A => A.card=7)).card :=
        (Nat.choose_le_choose 3 p5).trans (layers 3 (by decide))
      have eight : 5≤(F.filter (fun A => A.card=8)).card :=
        (Nat.choose_le_choose 4 p5).trans (layers 4 (by decide))
      have nine : 1≤(F.filter (fun A => A.card=9)).card :=
        (Nat.choose_le_choose 5 p5).trans (layers 5 (by decide))
      omega
  · have zero : (I 3).card=0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro A a
      obtain ⟨aF,a3,k⟩ := mem_filter.mp a
      exact e ⟨A,aF,a3,k⟩
    omega

#print axioms cardinalityWeighted_eleven_four_core_five_quintics
end UnionClosedBoundary
