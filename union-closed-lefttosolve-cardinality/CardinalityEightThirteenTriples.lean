import CardinalityEightTwelveTriples
import CardinalityEightNoSixFourFives
import CardinalityEightTwoSevenRanks

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Every eight-point family with at most thirteen triples satisfies the weighted inequality. -/
theorem cardinalityWeighted_eight_at_most_thirteen_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 13) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  change T.card ≤ 13 at ht
  by_cases hE1 : E.card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_seven F U htop hU hsub hu hmin hE1
  have e8 : E.card ≤ 8 := by
    calc
      _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = 8 := by rw [card_powersetCard,hU]; decide
  have zt : (T.card : ℤ) ≤ 13 := by exact_mod_cast ht
  have mix (hb : 99*(T.card : ℤ) ≤ 375+289*(E.card : ℤ)-8*(E.card : ℤ)^2+
      23*(P.card : ℤ)+18*(S.card : ℤ)+2*((Q.card : ℤ)-10-2*E.card)^2) :=
    cardinalityWeighted_eight_quartic_sensitive_credit F U htop hU hsub hu hmin hb
  have dir (hb : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card) :=
    cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin hb
  have small (hp : P.card ≤ 3) (hs : S.card ≤ 2) :=
    cardinalityWeighted_eight_at_most_ten_triples F U htop hU hsub hu hmin
      (eight_sparse_large_ranks_triple_cap F U hU hsub hu hp hs)
  have hq := eight_quartics_bounded_by_quintics F U hU hsub hu
  change 4*Q.card ≤ 56+10*P.card at hq
  by_cases he2 : E.card = 2
  · have ranks := eight_two_seven_sparse_rank_caps F U hU hsub hu he2
    change (S.card = 0 → P.card ≤ 3) ∧ (S.card = 1 → P.card ≤ 5 → Q.card ≤ 13) ∧
      (S.card = 2 → Q.card ≤ 18) at ranks
    by_cases hs0 : S.card = 0
    · exact small (ranks.1 hs0) (by omega)
    by_cases hs1 : S.card = 1
    · by_cases hp3 : P.card ≤ 3
      · exact small hp3 (by omega)
      by_cases hp5 : P.card ≤ 5
      · have hq13 := ranks.2.1 hs1 hp5
        exact dir (by omega)
      obtain ⟨D,hD⟩ := card_eq_one.mp hs1
      have hDm : D ∈ S := by rw [hD]; exact mem_singleton_self _
      obtain ⟨hDf,hD6⟩ := mem_filter.mp hDm
      have only6 (A : Finset V) (hA : A ∈ F) (hA6 : A.card = 6) : A = D := by
        have hm : A ∈ S := mem_filter.mpr ⟨hA,hA6⟩
        rwa [hD,mem_singleton] at hm
      have hd0 : D ≠ ∅ := fun h => by simp [h] at hD6
      have hc := eight_two_seven_quartic_bound F U D hU hsub hu he2 only6 (Or.inr ⟨hDf,hD6⟩)
      rw [if_neg hd0] at hc
      change Q.card ≤ 15 at hc
      exact dir (by omega)
    by_cases hs2 : S.card = 2
    · by_cases hp3 : P.card ≤ 3
      · exact small hp3 (by omega)
      have hq18 := ranks.2.2 hs2
      exact dir (by omega)
    by_cases hp4 : P.card ≤ 4
    · exact dir (by omega)
    by_cases hd : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
    · exact dir hd
    have zp : (5 : ℤ) ≤ P.card := by exact_mod_cast (show 5 ≤ P.card by omega)
    have zs : (3 : ℤ) ≤ S.card := by exact_mod_cast (show 3 ≤ S.card by omega)
    have zq : (26 : ℤ) ≤ Q.card := by exact_mod_cast (show 26 ≤ Q.card by omega)
    apply mix
    rw [he2]
    norm_num
    nlinarith [sq_nonneg ((Q.card : ℤ)-26)]
  by_cases he3 : E.card = 3
  · by_cases hs0 : S.card = 0
    · by_cases hp4 : P.card ≤ 4
      · exact cardinalityWeighted_eight_at_most_twelve_triples F U htop hU hsub hu hmin
          (eight_no_six_four_fives_triple_cap F U hU hsub hu hp4 (by omega : S.card ≤ 0))
      by_cases hp5 : P.card = 5
      · by_cases hd : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
        · exact dir hd
        have zq : (20 : ℤ) ≤ Q.card := by exact_mod_cast (show 20 ≤ Q.card by omega)
        apply mix
        rw [he3,hs0,hp5]
        norm_num
        nlinarith [sq_nonneg ((Q.card : ℤ)-20)]
      apply mix
      have zp : (6 : ℤ) ≤ P.card := by exact_mod_cast (show 6 ≤ P.card by omega)
      rw [he3,hs0]
      norm_num
      nlinarith [sq_nonneg ((Q.card : ℤ)-16)]
    by_cases hp4 : P.card ≤ 4
    · by_cases hs1 : S.card = 1
      · have hr := eight_refined_quartic_bound F U hU hsub hu (by omega : P.card ≤ 5)
          (by omega : S.card ≤ 8)
        change 4*Q.card ≤ 60+6*P.card at hr
        exact dir (by omega)
      · exact dir (by omega)
    apply mix
    have zp : (5 : ℤ) ≤ P.card := by exact_mod_cast (show 5 ≤ P.card by omega)
    have zs : (1 : ℤ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
    rw [he3]
    norm_num
    nlinarith [sq_nonneg ((Q.card : ℤ)-16)]
  apply mix
  have cred : 1287 ≤ (375 : ℤ) + 289*E.card - 8*(E.card : ℤ)^2 := by
    rcases (show E.card = 4 ∨ E.card = 5 ∨ E.card = 6 ∨ E.card = 7 ∨ E.card = 8 by omega) with h|h|h|h|h <;>
      rw [h] <;> decide
  nlinarith [sq_nonneg ((Q.card : ℤ)-10-2*E.card)]

#print axioms cardinalityWeighted_eight_at_most_thirteen_triples
end UnionClosedBoundary
