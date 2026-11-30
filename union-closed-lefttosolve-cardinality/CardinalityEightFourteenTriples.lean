import CardinalityEightThirteenTriples
import CardinalityEightQuinticComplementBudget
import CardinalityEightDenseSixScore
import CardinalityEightTwoSevenDense
import CardinalityEightSmallQuinticSparse
import CardinalityEightElevenQuarticsSix
import CardinalityEightThreeSevenQuartic

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The eight-element weighted inequality for all families with at most fourteen triples. -/
theorem cardinalityWeighted_eight_at_most_fourteen_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 14) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  change T.card ≤ 14 at ht
  by_cases hE1 : E.card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_seven F U htop hU hsub hu hmin hE1
  have e8 : E.card ≤ 8 := by
    calc
      _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = 8 := by rw [card_powersetCard,hU]; decide
  have zt : (T.card : ℤ) ≤ 14 := by exact_mod_cast ht
  have mix (hb : 99*(T.card : ℤ) ≤ 375+289*(E.card : ℤ)-8*(E.card : ℤ)^2+
      23*(P.card : ℤ)+18*(S.card : ℤ)+2*((Q.card : ℤ)-10-2*E.card)^2) :=
    cardinalityWeighted_eight_quartic_sensitive_credit F U htop hU hsub hu hmin hb
  have dir (hb : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card) :=
    cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin hb
  have sparse (hp : P.card ≤ 3) (hs : S.card ≤ 2) :=
    cardinalityWeighted_eight_at_most_ten_triples F U htop hU hsub hu hmin
      (eight_sparse_large_ranks_triple_cap F U hU hsub hu hp hs)
  have hq := eight_quartics_bounded_by_quintics F U hU hsub hu
  change 4*Q.card ≤ 56+10*P.card at hq
  by_cases he2 : E.card = 2
  · have ranks := eight_two_seven_dense_quartic_profiles F U hU hsub hu he2
    change (S.card = 1 → 11 ≤ Q.card → ∃ D ∈ F, D.card = 6 ∧
      ∀ A ∈ F, A.card = 4 → A ⊆ D) ∧ (S.card = 2 → Q.card ≤ 15) ∧
      (S.card = 3 → Q.card ≤ 24) at ranks
    by_cases hs0 : S.card = 0
    · have cap := eight_two_seven_sparse_rank_caps F U hU hsub hu he2
      exact sparse (cap.1 hs0) (by omega)
    by_cases hs1 : S.card = 1
    · by_cases hp4 : P.card ≤ 4
      · by_cases hp3 : P.card ≤ 3
        · exact sparse hp3 (by omega)
        have q10 : Q.card ≤ 10 := by
          by_contra! hq
          obtain ⟨D,_,hd,subQ⟩ := ranks.1 hs1 hq
          have hp5 : 5 ≤ P.card := eleven_quartics_inside_force_five_quintics F D hd hu hq subQ
          omega
        exact dir (by omega)
      by_cases hq11 : Q.card ≤ 11
      · exact dir (by omega)
      obtain ⟨D,hD,hd,hqD⟩ := ranks.1 hs1 (by omega)
      exact cardinalityWeighted_eight_dense_six F U D htop hU hD hd hsub hu hmin
        (ht.trans (by decide)) (by omega : 12 ≤ Q.card) hqD (by omega : 2 ≤ E.card)
    by_cases hs2 : S.card = 2
    · by_cases hp3 : P.card ≤ 3
      · exact sparse hp3 (by omega)
      have hq15 := ranks.2.1 hs2
      exact dir (by omega)
    by_cases hs3 : S.card = 3
    · by_cases hp2 : P.card ≤ 2
      · exact cardinalityWeighted_eight_at_most_ten_triples F U htop hU hsub hu hmin
          (eight_small_quintic_sparse_triples F U hU hsub hu hp2 (by omega : S.card ≤ 3))
      by_cases hp5 : P.card ≤ 5
      · have hqr := eight_refined_quartic_bound F U hU hsub hu (by omega : P.card ≤ 5)
          (by omega : S.card ≤ 8)
        change 4*Q.card ≤ 60+6*P.card at hqr
        exact dir (by omega)
      have hc := ranks.2.2 hs3
      exact dir (by omega)
    by_cases hp7 : P.card ≤ 7
    · exact dir (by omega)
    by_cases hd : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
    · exact dir hd
    have zp : (8 : ℤ) ≤ P.card := by exact_mod_cast (show 8 ≤ P.card by omega)
    have zs : (4 : ℤ) ≤ S.card := by exact_mod_cast (show 4 ≤ S.card by omega)
    have zq : (34 : ℤ) ≤ Q.card := by exact_mod_cast (show 34 ≤ Q.card by omega)
    apply mix
    rw [he2]
    norm_num
    nlinarith [sq_nonneg ((Q.card : ℤ)-34)]
  by_cases he3 : E.card = 3
  · by_cases hs0 : S.card = 0
    · have hn (A : Finset V) (hA : A ∈ F) : A.card ≠ 6 := fun h =>
        notMem_empty A (card_eq_zero.mp hs0 ▸ mem_filter.mpr ⟨hA,h⟩)
      have hp := eight_no_six_quintic_budget F U hU hsub hu hn
      change 3*P.card ≤ 8+2*E.card at hp
      exact cardinalityWeighted_eight_at_most_twelve_triples F U htop hU hsub hu hmin
        (eight_no_six_four_fives_triple_cap F U hU hsub hu (by omega : P.card ≤ 4) (by omega : S.card ≤ 0))
    by_cases hs1 : S.card = 1
    · by_cases hp4 : P.card ≤ 4
      · by_cases hp3 : P.card ≤ 3
        · exact sparse hp3 (by omega)
        have q20 : Q.card ≤ 20 := eight_three_sevens_one_six_quartic_cap F U hU hsub hu he3 hs1
        exact dir (by omega)
      by_cases hd : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
      · exact dir hd
      have zq : (23 : ℤ) ≤ Q.card := by exact_mod_cast (show 23 ≤ Q.card by omega)
      have zp : (5 : ℤ) ≤ P.card := by exact_mod_cast (show 5 ≤ P.card by omega)
      apply mix
      rw [he3,hs1]
      norm_num
      nlinarith [sq_nonneg ((Q.card : ℤ)-23)]
    by_cases hp6 : P.card ≤ 6
    · exact dir (by omega)
    by_cases hd : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
    · exact dir hd
    have zq : (32 : ℤ) ≤ Q.card := by exact_mod_cast (show 32 ≤ Q.card by omega)
    have zp : (7 : ℤ) ≤ P.card := by exact_mod_cast (show 7 ≤ P.card by omega)
    have zs : (2 : ℤ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    apply mix
    rw [he3]
    norm_num
    nlinarith [sq_nonneg ((Q.card : ℤ)-32)]
  apply mix
  have cred : 1386 ≤ (375 : ℤ) + 289*E.card - 8*(E.card : ℤ)^2 := by
    rcases (show E.card = 4 ∨ E.card = 5 ∨ E.card = 6 ∨ E.card = 7 ∨ E.card = 8 by omega) with h|h|h|h|h <;>
      rw [h] <;> decide
  nlinarith [sq_nonneg ((Q.card : ℤ)-10-2*E.card)]

#print axioms cardinalityWeighted_eight_at_most_fourteen_triples
end UnionClosedBoundary
