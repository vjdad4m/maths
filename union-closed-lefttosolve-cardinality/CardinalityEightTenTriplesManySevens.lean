import CardinalityEightDirectRankCredit
import CardinalityEightLargeRankCredit
import CardinalityEightIncompleteQuinticCredit
import CardinalityEightTwoCompleteFives
import CardinalityEightQuarticsNoSix

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Two seven-sets suffice on eight points for arbitrary families with
at most ten three-sets. -/
theorem cardinalityWeighted_eight_ten_triples_many_sevens
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 10)
    (h7 : 2 ≤ (F.filter (fun A => A.card = 7)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  change T.card ≤ 10 at ht
  change 2 ≤ E.card at h7
  have e8 : E.card ≤ 8 := by
    calc
      _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = 8 := by rw [card_powersetCard,hU]; decide
  have cred : 921 ≤ (375 : ℤ) + 289*E.card - 8*(E.card : ℤ)^2 := by
    rcases (show E.card = 2 ∨ E.card = 3 ∨ E.card = 4 ∨
      E.card = 5 ∨ E.card = 6 ∨ E.card = 7 ∨ E.card = 8 by omega) with e|e|e|e|e|e|e <;>
      rw [e] <;> decide
  have ht' : (T.card : ℤ) ≤ 10 := by exact_mod_cast ht
  by_cases hP3 : 3 ≤ P.card
  · apply cardinalityWeighted_eight_large_rank_credit F U htop hU hsub hu hmin
    change 99*(T.card : ℤ) ≤ 375 + 289*(E.card : ℤ) - 8*(E.card : ℤ)^2 +
      23*(P.card : ℤ) + 18*(S.card : ℤ)
    have hp : (P.card : ℤ) ≥ 3 := by exact_mod_cast hP3
    omega
  by_cases hS0 : S.card = 0
  · have hn6 (A : Finset V) (ha : A ∈ F) : A.card ≠ 6 := by
      intro h6
      have hm : A ∈ S := mem_filter.mpr ⟨ha,h6⟩
      rw [card_eq_zero.mp hS0] at hm
      exact notMem_empty _ hm
    have hq := eight_no_six_quartics_bound F U hU hsub hu hn6
    change 6 * Q.card ≤ 28 + 20 * P.card at hq
    apply cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin
    change 11*T.card + 4*Q.card ≤ 63 + 7*P.card + 22*S.card + 41*E.card
    omega
  have hq := eight_quartics_bounded_by_quintics F U hU hsub hu
  change 4*Q.card ≤ 56 + 10*P.card at hq
  by_cases hsmall : P.card ≤ 1 ∨ 2 ≤ S.card
  · apply cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin
    change 11*T.card + 4*Q.card ≤ 63 + 7*P.card + 22*S.card + 41*E.card
    rcases hsmall with h | h
    · rcases (show P.card = 0 ∨ P.card = 1 by omega) with hp|hp <;> omega
    · omega
  push Not at hsmall
  have hP2 : P.card = 2 := by omega
  have hS1 : S.card = 1 := by omega
  obtain ⟨W,hW,hW5,hI⟩ := eight_two_fives_some_incomplete F U hU hsub hu hP2 hS1.le
  apply cardinalityWeighted_eight_credit_incomplete_quintic F U W htop hU hsub hu hmin hW hW5 hI
  change 99*(T.card : ℤ) ≤ 383 + 289*(E.card : ℤ) - 8*(E.card : ℤ)^2 +
    23*(P.card : ℤ) + 18*(S.card : ℤ)
  rw [hP2,hS1]
  omega

#print axioms cardinalityWeighted_eight_ten_triples_many_sevens
end UnionClosedBoundary
