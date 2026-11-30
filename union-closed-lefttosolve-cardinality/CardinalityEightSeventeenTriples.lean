import CardinalityEightTwoSevenLargeScore
import CardinalityEightFifteenTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The seven- and six-set credits close all eight-point families up to
seventeen triples. The same arithmetic extends to nineteen triples
whenever at least five sextics occur. -/
theorem cardinalityWeighted_eight_seventeen_or_more_sixes
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 17 ∨
      ((F.filter (fun A => A.card = 3)).card ≤ 19 ∧
       5 ≤ (F.filter (fun A => A.card = 6)).card)) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  change T.card ≤ 17 ∨ T.card ≤ 19 ∧ 5 ≤ S.card at ht
  by_cases he : E.card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_seven F U htop hU hsub hu hmin he
  by_cases he2 : E.card = 2
  · exact cardinalityWeighted_eight_exactly_two_sevens F U htop hU hsub hu hmin he2
  by_cases hs : S.card ≤ 3
  · exact cardinalityWeighted_eight_at_most_three_sixes F U htop hU hsub hu hmin hs
  have ht19 : T.card ≤ 19 := by omega
  have h8 : E.card ≤ 8 := by
    calc
      _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = 8 := by rw [card_powersetCard,hU]; decide
  have hq := eight_quartics_bounded_by_quintics F U hU hsub hu
  change 4*Q.card ≤ 56+10*P.card at hq
  by_cases hd : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
  · exact cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin hd
  have hp : 6 ≤ P.card := by omega
  have zp : (6 : ℤ) ≤ P.card := by exact_mod_cast hp
  have zs : (4 : ℤ) ≤ S.card := by exact_mod_cast (show 4 ≤ S.card by omega)
  have zt : (T.card : ℤ) ≤ 19 := by exact_mod_cast ht19
  have zq : (33 : ℤ) ≤ Q.card := by exact_mod_cast (show 33 ≤ Q.card by omega)
  by_cases he3 : E.card = 3
  · by_cases hs4 : S.card = 4
    · have t17 : (T.card : ℤ) ≤ 17 := by exact_mod_cast (show T.card ≤ 17 by omega)
      apply cardinalityWeighted_eight_quartic_sensitive_credit F U htop hU hsub hu hmin
      change 99*(T.card : ℤ) ≤ 375+289*(E.card : ℤ)-8*(E.card : ℤ)^2+
        23*(P.card : ℤ)+18*(S.card : ℤ)+2*((Q.card : ℤ)-10-2*E.card)^2
      rw [he3,hs4]
      norm_num
      nlinarith [sq_nonneg ((Q.card : ℤ)-33)]
    have zS5 : (5 : ℤ) ≤ S.card := by exact_mod_cast (show 5 ≤ S.card by omega)
    apply cardinalityWeighted_eight_quartic_sensitive_credit F U htop hU hsub hu hmin
    change 99*(T.card : ℤ) ≤ 375+289*(E.card : ℤ)-8*(E.card : ℤ)^2+
      23*(P.card : ℤ)+18*(S.card : ℤ)+2*((Q.card : ℤ)-10-2*E.card)^2
    rw [he3]
    norm_num
    nlinarith [sq_nonneg ((Q.card : ℤ)-33)]
  have zq4 : (43 : ℤ) ≤ Q.card := by exact_mod_cast (show 43 ≤ Q.card by omega)
  have cred : 1403 ≤ (375 : ℤ)+289*E.card-8*(E.card : ℤ)^2 := by
    rcases (show E.card = 4 ∨ E.card = 5 ∨ E.card = 6 ∨ E.card = 7 ∨ E.card = 8 by omega)
      with h|h|h|h|h <;> rw [h] <;> decide
  have zE : (E.card : ℤ) ≤ 8 := by exact_mod_cast h8
  have gap : 17 ≤ (Q.card : ℤ)-10-2*E.card := by omega
  apply cardinalityWeighted_eight_quartic_sensitive_credit F U htop hU hsub hu hmin
  change 99*(T.card : ℤ) ≤ 375+289*(E.card : ℤ)-8*(E.card : ℤ)^2+
    23*(P.card : ℤ)+18*(S.card : ℤ)+2*((Q.card : ℤ)-10-2*E.card)^2
  nlinarith [sq_nonneg ((Q.card : ℤ)-10-2*E.card-17)]

#print axioms cardinalityWeighted_eight_seventeen_or_more_sixes
end UnionClosedBoundary
