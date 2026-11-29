import CardinalitySevenComplete
import Mathlib.Data.Finset.Max

namespace UnionClosedBoundary
open Finset

/-- Among any nonempty family of pairs of a four-point set, some point
is omitted by a pair and has weighted incidence balance at least -5. -/
theorem pair_score_four {V : Type*} [DecidableEq V] (W : Finset V)
    (hW : W.card = 4) (P : Finset (Finset V)) (hP : P ⊆ W.powersetCard 2)
    (hne : P.Nonempty) :
    ∃ v ∈ W, (∃ A ∈ P, v ∉ A) ∧ 4 * P.card ≤ 7 * (P.filter (fun A => v ∈ A)).card + 5 := by
  classical
  let deg (v : V) := (P.filter (fun A => v ∈ A)).card
  have h6 : P.card ≤ 6 := by
    have hh := card_le_card hP
    rw [card_powersetCard,hW] at hh
    exact hh
  by_cases hsmall : P.card ≤ 3
  · by_cases htwo : 1 < P.card
    · obtain ⟨A,hA,B,hB,hn⟩ := one_lt_card.mp htwo
      obtain ⟨haW,ha2⟩ := mem_powersetCard.mp (hP hA)
      have hb2 := (mem_powersetCard.mp (hP hB)).2
      have hs : ¬ A ⊆ B := fun hs => hn (eq_of_subset_of_card_le hs (by omega))
      obtain ⟨v,hv,hvB⟩ := not_subset.mp hs
      have hpos : 1 ≤ deg v := card_pos.mpr ⟨A,mem_filter.mpr ⟨hA,hv⟩⟩
      exact ⟨v,haW hv,⟨B,hB,hvB⟩,by change 4 * P.card ≤ 7 * deg v + 5; omega⟩
    · obtain ⟨A,hA⟩ := hne
      obtain ⟨haW,ha2⟩ := mem_powersetCard.mp (hP hA)
      have hpos : 0 < (W \ A).card := by rw [card_sdiff_of_subset haW,hW,ha2]; decide
      obtain ⟨v,hv⟩ := card_pos.mp hpos
      obtain ⟨hvW,hvA⟩ := mem_sdiff.mp hv
      exact ⟨v,hvW,⟨A,hA,hvA⟩,by omega⟩
  · have sumdeg : ∑ v ∈ W, deg v = 2 * P.card := by
      calc
        _ = ∑ v ∈ W, ∑ A ∈ P, (if v ∈ A then 1 else 0) := by
          apply sum_congr rfl
          intro v _
          rw [← sum_filter]
          simp [deg]
        _ = ∑ A ∈ P, ∑ v ∈ W, (if v ∈ A then 1 else 0) := sum_comm
        _ = ∑ _A ∈ P, (2 : ℕ) := by
          apply sum_congr rfl
          intro A hA
          obtain ⟨hAW,hA2⟩ := mem_powersetCard.mp (hP hA)
          have e : W.filter (fun v => v ∈ A) = A := by
            ext v
            exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hAW h,h⟩⟩
          rw [← sum_filter,e]
          simp [hA2]
        _ = _ := by simp [Nat.mul_comm]
    obtain ⟨v,hvW,hvMax⟩ := exists_max_image W deg (card_pos.mp (by omega))
    have hAv : ∑ x ∈ W, deg x ≤ 4 * deg v := by
      calc
        _ ≤ ∑ _ ∈ W, deg v := sum_le_sum hvMax
        _ = _ := by simp [hW]
    let Q := P.filter (fun A => v ∈ A)
    have hQsub : Q.image (fun A => A.erase v) ⊆ (W.erase v).powersetCard 1 := by
      intro R hR
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hR
      obtain ⟨hAP,hvA⟩ := mem_filter.mp hA
      obtain ⟨hAW,hA2⟩ := mem_powersetCard.mp (hP hAP)
      exact mem_powersetCard.mpr ⟨erase_subset_erase _ hAW,by rw [card_erase_of_mem hvA,hA2]⟩
    have hQeq : (Q.image (fun A => A.erase v)).card = deg v := by
      apply card_image_of_injOn
      intro A hA B hB h
      exact (insert_erase (mem_filter.mp hA).2).symm.trans
        ((congrArg (insert v) h).trans (insert_erase (mem_filter.mp hB).2))
    have max3 := card_le_card hQsub
    rw [hQeq,card_powersetCard,card_erase_of_mem hvW,hW] at max3
    have hmiss : ∃ A ∈ P, v ∉ A := by
      by_contra! hall
      have he : P.filter (fun A => v ∈ A) = P := filter_eq_self.mpr hall
      have hhe : deg v = P.card := congrArg card he
      change deg v ≤ 3 at max3
      omega
    refine ⟨v,hvW,hmiss,?_⟩
    change 4 * P.card ≤ 7 * deg v + 5
    omega

#print axioms pair_score_four
end UnionClosedBoundary
