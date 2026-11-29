import CardinalityEightCompleteQuinticPair
import CardinalityQuarticRefinedIncidence
import CardinalityEightDirectRankCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- If there are at most five quintics and eight six-sets, the refined
incidence budget can charge at most one complete quintic. -/
theorem eight_refined_quartic_bound
    (F : Finset (Finset V)) (U : Finset V) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (h5 : (F.filter (fun A => A.card = 5)).card ≤ 5)
    (h6 : (F.filter (fun A => A.card = 6)).card ≤ 8) :
    4*(F.filter (fun A => A.card = 4)).card ≤
      60 + 6*(F.filter (fun A => A.card = 5)).card := by
  classical
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let inside (A : Finset V) := Q.filter (fun B => B ⊆ A)
  let complete := P.filter (fun A => (inside A).card = 5)
  have propQ (A : Finset V) (ha : A ∈ Q) : A ⊆ U ∧ A.card = 4 := by
    exact ⟨hsub _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have propP (A : Finset V) (ha : A ∈ P) : A ⊆ U ∧ A.card = 5 := by
    exact ⟨hsub _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have ins_sub (A : Finset V) : inside A ⊆ A.powersetCard 4 :=
    fun B hb => mem_powersetCard.mpr ⟨(mem_filter.mp hb).2,(propQ B (mem_filter.mp hb).1).2⟩
  have ins_bound (A : Finset V) (ha : A ∈ P) : (inside A).card ≤ 5 := by
    have h := card_le_card (ins_sub A)
    rw [card_powersetCard,(propP A ha).2] at h
    exact h
  have cprop (A : Finset V) (ha : A ∈ complete) :
      ∀ X ⊆ A, X.card = 4 → X ∈ F := by
    obtain ⟨hA,hc⟩ := mem_filter.mp ha
    have h : inside A = A.powersetCard 4 := eq_of_subset_of_card_le (ins_sub A)
      (by rw [card_powersetCard,(propP A hA).2,hc]; decide)
    intro X hx hx4
    have hm : X ∈ inside A := h.symm ▸ mem_powersetCard.mpr ⟨hx,hx4⟩
    exact (mem_filter.mp (mem_filter.mp hm).1).1
  have c1 : complete.card ≤ 1 := by
    apply card_le_one.mpr
    intro A ha B hb
    by_contra h
    obtain ⟨ha',_⟩ := mem_filter.mp ha
    obtain ⟨hb',_⟩ := mem_filter.mp hb
    have hlarge := eight_complete_quintic_pair_forces_large_ranks F U A B hU
      (mem_filter.mp ha').1 (mem_filter.mp hb').1 (propP A ha').2 (propP B hb').2 h
      hsub hu (cprop A ha) (cprop B hb)
    omega
  have ch (W : Finset V) (hW : W ∈ P) :
      ((inside W).card).choose 2 ≤ 6 + (if (inside W).card = 5 then 4 else 0) := by
    by_cases h : (inside W).card = 5
    · rw [h,if_pos rfl]; decide
    · have h0 := ins_bound W hW
      have hn : (inside W).card ≤ 4 := by omega
      rw [if_neg h]
      exact Nat.choose_le_choose 2 hn
  have hc := sum_le_sum ch
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,nsmul_eq_mul] at hc
  change (∑ W ∈ P, ((inside W).card).choose 2) ≤ P.card*6 + complete.card*4 at hc
  have hq := quartics_refined_quintic_incidence Q P U propQ propP (by
    intro A hA B hB _ hint
    have hA4 := (propQ A hA).2
    have hB4 := (propQ B hB).2
    have hi := card_union_add_card_inter A B
    exact mem_filter.mpr ⟨hu _ (mem_filter.mp hA).1 _ (mem_filter.mp hB).1,by omega⟩)
  rw [hU] at hq
  change 4*Q.card ≤ 56 + ∑ W ∈ P, ((inside W).card).choose 2 at hq
  change 4*Q.card ≤ 60 + 6*P.card
  omega

#print axioms eight_refined_quartic_bound
end UnionClosedBoundary
