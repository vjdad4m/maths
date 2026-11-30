import CardinalityEightNoSixComplete
import CardinalityEightThreeSevenQuarticSharp

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The eight-point inequality for at most fifteen triples and at least three seven-sets. -/
theorem cardinalityWeighted_eight_fifteen_triples_many_sevens
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 15)
    (hE3 : 3 ≤ (F.filter (fun A => A.card = 7)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  change T.card ≤ 15 at ht
  change 3 ≤ E.card at hE3
  have e8 : E.card ≤ 8 := by
    calc
      _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = 8 := by rw [card_powersetCard,hU]; decide
  have zt : (T.card : ℤ) ≤ 15 := by exact_mod_cast ht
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
  by_cases hs0 : S.card = 0
  · have hn (A : Finset V) (hA : A ∈ F) : A.card ≠ 6 := fun h =>
      notMem_empty A (card_eq_zero.mp hs0 ▸ mem_filter.mpr ⟨hA,h⟩)
    exact cardinalityWeighted_eight_no_sixes F U htop hU hsub hu hmin hn
  by_cases he3 : E.card = 3
  · by_cases hs1 : S.card = 1
    · by_cases hp3 : P.card ≤ 3
      · exact sparse hp3 (by omega)
      have hsharp := eight_three_sevens_one_six_sharp_quartic_cap F U hU hsub hu he3 hs1
      change Q.card ≤ 15 at hsharp
      exact dir (by omega)
    by_cases hp3 : P.card ≤ 3
    · exact dir (by omega)
    by_cases hp5 : P.card ≤ 5
    · by_cases hs8 : S.card ≤ 8
      · have hqr := eight_refined_quartic_bound F U hU hsub hu hp5 hs8
        change 4*Q.card ≤ 60+6*P.card at hqr
        exact dir (by omega)
      · exact dir (by omega)
    by_cases hd : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
    · exact dir hd
    have zq : (27 : ℤ) ≤ Q.card := by exact_mod_cast (show 27 ≤ Q.card by omega)
    have zp : (6 : ℤ) ≤ P.card := by exact_mod_cast (show 6 ≤ P.card by omega)
    have zs : (2 : ℤ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
    apply mix
    rw [he3]
    norm_num
    nlinarith [sq_nonneg ((Q.card : ℤ)-27)]
  by_cases he4 : E.card = 4
  · by_cases hp5 : P.card ≤ 5
    · exact dir (by omega)
    by_cases hd : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
    · exact dir hd
    have zq : (29 : ℤ) ≤ Q.card := by exact_mod_cast (show 29 ≤ Q.card by omega)
    have zp : (6 : ℤ) ≤ P.card := by exact_mod_cast (show 6 ≤ P.card by omega)
    have zs : (1 : ℤ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
    apply mix
    rw [he4]
    norm_num
    nlinarith [sq_nonneg ((Q.card : ℤ)-29)]
  apply mix
  have cred : 1584 ≤ (375 : ℤ) + 289*E.card - 8*(E.card : ℤ)^2 := by
    rcases (show E.card = 5 ∨ E.card = 6 ∨ E.card = 7 ∨ E.card = 8 by omega) with h|h|h|h <;>
      rw [h] <;> decide
  nlinarith [sq_nonneg ((Q.card : ℤ)-10-2*E.card)]

#print axioms cardinalityWeighted_eight_fifteen_triples_many_sevens
end UnionClosedBoundary
