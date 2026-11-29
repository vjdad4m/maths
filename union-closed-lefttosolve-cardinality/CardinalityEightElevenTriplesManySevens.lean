import CardinalityEightLargeRankCredit
import CardinalityEightDirectRankCredit
import CardinalityEightQuarticsNoSix
import CardinalityEightRefinedQuarticBound
import CardinalityEightCliqueRelabel
import CardinalityEightSparseHighRanks

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- At most eleven triples suffice on eight points if at least two seven-sets occur. -/
theorem cardinalityWeighted_eight_eleven_triples_many_sevens
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 11)
    (h7 : 2 ≤ (F.filter (fun A => A.card = 7)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  change T.card ≤ 11 at ht
  change 2 ≤ E.card at h7
  have e8 : E.card ≤ 8 := by
    calc
      _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = 8 := by rw [card_powersetCard,hU]; decide
  have mixed (hb : 99*(T.card : ℤ) ≤ 375 + 289*(E.card : ℤ) - 8*(E.card : ℤ)^2 +
      23*(P.card : ℤ) + 18*(S.card : ℤ)) :=
    cardinalityWeighted_eight_large_rank_credit F U htop hU hsub hu hmin hb
  have direct (hb : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card) :=
    cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin hb
  have zt : (T.card : ℤ) ≤ 11 := by exact_mod_cast ht
  by_cases he2 : E.card = 2
  · have mixed2 (hb : 1089 ≤ 921 + 23*(P.card : ℤ) + 18*(S.card : ℤ)) :
        99*(T.card : ℤ) ≤ 375 + 289*(E.card : ℤ) - 8*(E.card : ℤ)^2 +
          23*(P.card : ℤ) + 18*(S.card : ℤ) := by rw [he2]; norm_num; omega
    by_cases hs0 : S.card = 0
    · have hz (A : Finset V) (ha : A ∈ F) : A.card ≠ 6 := fun h =>
        notMem_empty A (card_eq_zero.mp hs0 ▸ mem_filter.mpr ⟨ha,h⟩)
      have hc := eight_two_seven_quartic_bound F U ∅ hU hsub hu he2
        (fun A hA h6 => False.elim (hz A hA h6)) (Or.inl rfl)
      rw [if_pos rfl] at hc
      change Q.card ≤ 7 at hc
      apply direct
      by_cases hp0 : P.card = 0
      · have hq := eight_no_six_quartics_bound F U hU hsub hu hz
        change 6*Q.card ≤ 28+20*P.card at hq
        omega
      · omega
    by_cases hs1 : S.card = 1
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
      apply direct
      by_cases hp2 : 2 ≤ P.card
      · omega
      by_cases hp0 : P.card = 0
      · have hz (A : Finset V) (hA : A ∈ F) (h5 : A.card = 5) : A = ∅ :=
          False.elim (notMem_empty A (card_eq_zero.mp hp0 ▸ mem_filter.mpr ⟨hA,h5⟩))
        have hq := eight_quartics_one_five_one_six F U ∅ D hU hsub hu (by simp) hD6.le hz only6
        change Q.card ≤ 7 at hq
        omega
      · obtain ⟨W,hW⟩ := card_eq_one.mp (show P.card = 1 by omega)
        have hWm : W ∈ P := by rw [hW]; exact mem_singleton_self _
        obtain ⟨_,hW5⟩ := mem_filter.mp hWm
        have only5 (A : Finset V) (hA : A ∈ F) (hA5 : A.card = 5) : A = W := by
          have hm : A ∈ P := mem_filter.mpr ⟨hA,hA5⟩
          rwa [hW,mem_singleton] at hm
        have hq := eight_quartics_one_five_one_six F U W D hU hsub hu hW5.le hD6.le only5 only6
        rw [hW5] at hq
        change Q.card ≤ 12 at hq
        omega
    by_cases hp6 : 6 ≤ P.card
    · have zp : (6 : ℤ) ≤ P.card := by exact_mod_cast hp6
      have zs : (2 : ℤ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
      exact mixed (mixed2 (by omega))
    by_cases hs2 : S.card = 2
    · have hq := eight_refined_quartic_bound F U hU hsub hu (show P.card ≤ 5 by omega)
        (show S.card ≤ 8 by omega)
      change 4*Q.card ≤ 60+6*P.card at hq
      exact direct (by omega)
    have hq := eight_quartics_bounded_by_quintics F U hU hsub hu
    change 4*Q.card ≤ 56+10*P.card at hq
    exact direct (by omega)
  · have cred : 1089 ≤ (375 : ℤ) + 289*E.card - 8*(E.card : ℤ)^2 := by
      rcases (show E.card = 3 ∨ E.card = 4 ∨ E.card = 5 ∨
        E.card = 6 ∨ E.card = 7 ∨ E.card = 8 by omega) with e|e|e|e|e|e <;>
        rw [e] <;> decide
    exact mixed (by omega)

#print axioms cardinalityWeighted_eight_eleven_triples_many_sevens
end UnionClosedBoundary
