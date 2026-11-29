import CardinalityEightAtMostOneSeven
import CardinalityEightElevenTriplesManySevens
import CardinalityEightQuarticSensitiveCredit
import CardinalityEightNoSixTwoFives

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- At twelve triples, only the small cases with exactly two seven-sets,
one or two six-sets, and at most three quintics remain. -/
theorem cardinalityWeighted_eight_twelve_triples_residual
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 12)
    (hres : ¬ (((F.filter (fun A => A.card = 7)).card = 2) ∧
      (((F.filter (fun A => A.card = 6)).card = 1 ∧ (F.filter (fun A => A.card = 5)).card ≤ 3) ∨
       ((F.filter (fun A => A.card = 6)).card = 2 ∧ (F.filter (fun A => A.card = 5)).card ≤ 2)))) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  change T.card ≤ 12 at ht
  change ¬ (E.card = 2 ∧ (S.card = 1 ∧ P.card ≤ 3 ∨ S.card = 2 ∧ P.card ≤ 2)) at hres
  by_cases hE1 : E.card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_seven F U htop hU hsub hu hmin hE1
  have e8 : E.card ≤ 8 := by
    calc
      _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = 8 := by rw [card_powersetCard,hU]; decide
  have zt : (T.card : ℤ) ≤ 12 := by exact_mod_cast ht
  have mix (hb : 99*(T.card : ℤ) ≤ 375+289*(E.card : ℤ)-8*(E.card : ℤ)^2+
      23*(P.card : ℤ)+18*(S.card : ℤ)+2*((Q.card : ℤ)-10-2*E.card)^2) :=
    cardinalityWeighted_eight_quartic_sensitive_credit F U htop hU hsub hu hmin hb
  have dir (hb : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card) :=
    cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin hb
  have hq := eight_quartics_bounded_by_quintics F U hU hsub hu
  change 4*Q.card ≤ 56+10*P.card at hq
  by_cases hs0 : S.card = 0
  · have hz (A : Finset V) (ha : A ∈ F) : A.card ≠ 6 := fun h =>
      notMem_empty A (card_eq_zero.mp hs0 ▸ mem_filter.mpr ⟨ha,h⟩)
    by_cases hp2 : P.card ≤ 2
    · exact cardinalityWeighted_eight_eleven_triples_many_sevens F U htop hU hsub hu hmin
        ((eight_no_six_few_fives_triple_cap F U hU hsub hu hz hp2).trans (by decide))
        (by omega : 2 ≤ E.card)
    by_cases he2 : E.card = 2
    · have hq7 := eight_two_seven_quartic_bound F U ∅ hU hsub hu he2
        (fun A hA h6 => False.elim (hz A hA h6)) (Or.inl rfl)
      rw [if_pos rfl] at hq7
      exact dir (by change Q.card ≤ 7 at hq7; omega)
    apply mix
    have cred : 1170 ≤ (375 : ℤ) + 289*E.card - 8*(E.card : ℤ)^2 := by
      rcases (show E.card = 3 ∨ E.card = 4 ∨ E.card = 5 ∨
        E.card = 6 ∨ E.card = 7 ∨ E.card = 8 by omega) with e|e|e|e|e|e <;> rw [e] <;> decide
    have zp : (3 : ℤ) ≤ P.card := by exact_mod_cast (show 3 ≤ P.card by omega)
    nlinarith [sq_nonneg ((Q.card : ℤ)-10-2*E.card)]
  by_cases he2 : E.card = 2
  · by_cases hs1 : S.card = 1
    · obtain ⟨D,hD⟩ := card_eq_one.mp hs1
      have hDm : D ∈ S := by rw [hD]; exact mem_singleton_self _
      obtain ⟨hDf,hD6⟩ := mem_filter.mp hDm
      have only6 (A : Finset V) (hA : A ∈ F) (hA6 : A.card = 6) : A = D := by
        have hm : A ∈ S := mem_filter.mpr ⟨hA,hA6⟩
        rwa [hD,mem_singleton] at hm
      have hd0 : D ≠ ∅ := fun h => by simp [h] at hD6
      have hc := eight_two_seven_quartic_bound F U D hU hsub hu he2 only6 (Or.inr ⟨hDf,hD6⟩)
      rw [if_neg hd0] at hc
      change Q.card ≤ 15 at hc
      have hp4 : 4 ≤ P.card := by
        by_contra! hp
        exact hres ⟨he2,Or.inl ⟨hs1,by omega⟩⟩
      exact dir (by omega)
    by_cases hs2 : S.card = 2
    · by_cases hp5 : P.card ≤ 5
      · have hp3 : 3 ≤ P.card := by
          by_contra! hi
          exact hres ⟨he2,Or.inr ⟨hs2,by omega⟩⟩
        have hqr := eight_refined_quartic_bound F U hU hsub hu hp5 (by omega : S.card ≤ 8)
        change 4*Q.card ≤ 60+6*P.card at hqr
        exact dir (by omega)
      by_cases hdir : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
      · exact dir hdir
      have hq25 : (25 : ℤ) ≤ Q.card := by exact_mod_cast (show 25 ≤ Q.card by omega)
      have zp : (6 : ℤ) ≤ P.card := by exact_mod_cast (show 6 ≤ P.card by omega)
      apply mix
      rw [he2,hs2]
      norm_num
      nlinarith [sq_nonneg ((Q.card : ℤ)-25)]
    by_cases hs3 : S.card = 3
    · by_cases hdir : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
      · exact dir hdir
      have zp : (8 : ℤ) ≤ P.card := by exact_mod_cast (show 8 ≤ P.card by omega)
      have zq : (34 : ℤ) ≤ Q.card := by exact_mod_cast (show 34 ≤ Q.card by omega)
      apply mix
      rw [he2,hs3]
      norm_num
      nlinarith [sq_nonneg ((Q.card : ℤ)-34)]
    by_cases hp15 : P.card ≤ 15
    · exact dir (by omega)
    apply mix
    have zp : (16 : ℤ) ≤ P.card := by exact_mod_cast (show 16 ≤ P.card by omega)
    have zs : (4 : ℤ) ≤ S.card := by exact_mod_cast (show 4 ≤ S.card by omega)
    rw [he2]
    norm_num
    nlinarith [sq_nonneg ((Q.card : ℤ)-14)]
  · apply mix
    have cred : 1170 ≤ (375 : ℤ) + 289*E.card - 8*(E.card : ℤ)^2 := by
      rcases (show E.card = 3 ∨ E.card = 4 ∨ E.card = 5 ∨
        E.card = 6 ∨ E.card = 7 ∨ E.card = 8 by omega) with e|e|e|e|e|e <;> rw [e] <;> decide
    have zs : (1 : ℤ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
    nlinarith [sq_nonneg ((Q.card : ℤ)-10-2*E.card)]

#print axioms cardinalityWeighted_eight_twelve_triples_residual
end UnionClosedBoundary
