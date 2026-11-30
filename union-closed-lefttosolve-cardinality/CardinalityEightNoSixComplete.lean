import CardinalityEightFourteenTriples
import CardinalityEightCommonTripleRoot
import CardinalityEightIntersectingTripleRoot

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The entire eight-element weighted inequality when there is no six-set,
with no restriction on the number of triples or seven-sets. -/
theorem cardinalityWeighted_eight_no_sixes
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hno : ∀ A ∈ F, A.card ≠ 6) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let E := F.filter (fun A => A.card = 7)
  have e8 : E.card ≤ 8 := by
    calc
      _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = 8 := by rw [card_powersetCard,hU]; decide
  have hP := eight_no_six_quintic_budget F U hU hsub hu hno
  change 3*P.card ≤ 8+2*E.card at hP
  have t16 : T.card ≤ 16 := by
    by_contra! ht
    have hi (A : Finset V) (hA : A ∈ T) (B : Finset V) (hB : B ∈ T) :
        (A ∩ B).Nonempty := by
      have ha := (mem_filter.mp hA).2
      have hb := (mem_filter.mp hB).2
      have hu' := hu A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
      have hs := hno _ hu'
      have hc := card_union_add_card_inter A B
      exact card_pos.mp (by omega)
    obtain ⟨x,hx,hxT⟩ := eight_intersecting_triples_large_common_point T U hU (by omega)
      (fun A hA => ⟨hsub _ (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩) hi
    have budget := eight_common_triple_root_budget F U x hx hU hsub hu
      (fun A hA h3 => hxT A (mem_filter.mpr ⟨hA,h3⟩))
    change T.card*T.card ≤ 11*T.card+6*P.card at budget
    have z : (T.card : ℤ)*(T.card : ℤ) ≤ 11*(T.card : ℤ)+6*(P.card : ℤ) := by exact_mod_cast budget
    have zt : (17 : ℤ) ≤ T.card := by exact_mod_cast (show 17 ≤ T.card by omega)
    have zp : (P.card : ℤ) ≤ 8 := by exact_mod_cast (show P.card ≤ 8 by omega)
    nlinarith [sq_nonneg ((T.card : ℤ)-17)]
  by_cases hE : E.card ≤ 3
  · by_cases he1 : E.card ≤ 1
    · exact cardinalityWeighted_eight_at_most_one_seven F U htop hU hsub hu hmin he1
    by_cases he2 : E.card = 2
    · have cap := eight_two_seven_sparse_rank_caps F U hU hsub hu he2
      have hs0 : (F.filter (fun A => A.card = 6)).card = 0 := by
        rw [card_eq_zero]
        exact eq_empty_iff_forall_notMem.mpr (fun A ha => hno A (mem_filter.mp ha).1 (mem_filter.mp ha).2)
      exact cardinalityWeighted_eight_at_most_ten_triples F U htop hU hsub hu hmin
        (eight_sparse_large_ranks_triple_cap F U hU hsub hu (cap.1 hs0) (by omega))
    have hp4 : P.card ≤ 4 := by omega
    have hs0 : (F.filter (fun A => A.card = 6)).card ≤ 0 := by
      apply Nat.le_of_eq
      rw [card_eq_zero]
      exact eq_empty_iff_forall_notMem.mpr (fun A ha => hno A (mem_filter.mp ha).1 (mem_filter.mp ha).2)
    exact cardinalityWeighted_eight_at_most_twelve_triples F U htop hU hsub hu hmin
      (eight_no_six_four_fives_triple_cap F U hU hsub hu hp4 hs0)
  by_cases he4 : E.card = 4
  · have hq := eight_no_six_quartics_bound F U hU hsub hu hno
    change 6*Q.card ≤ 28+20*P.card at hq
    have hp5 : P.card ≤ 5 := by omega
    apply cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin
    change 11*T.card+4*Q.card ≤ 63+7*P.card+22*(F.filter (fun A => A.card = 6)).card+41*E.card
    rcases (show P.card = 0 ∨ P.card = 1 ∨ P.card = 2 ∨ P.card = 3 ∨ P.card = 4 ∨ P.card = 5 by omega)
      with h|h|h|h|h|h <;> omega
  have ze : 1584 ≤ (375 : ℤ)+289*E.card-8*(E.card : ℤ)^2 := by
    rcases (show E.card = 5 ∨ E.card = 6 ∨ E.card = 7 ∨ E.card = 8 by omega)
      with h|h|h|h <;> rw [h] <;> decide
  have zt : (T.card : ℤ) ≤ 16 := by exact_mod_cast t16
  apply cardinalityWeighted_eight_large_rank_credit F U htop hU hsub hu hmin
  change 99*(T.card : ℤ) ≤ 375+289*(E.card : ℤ)-8*(E.card : ℤ)^2+
    23*(P.card : ℤ)+18*((F.filter (fun A => A.card = 6)).card : ℤ)
  omega

#print axioms cardinalityWeighted_eight_no_sixes
end UnionClosedBoundary
