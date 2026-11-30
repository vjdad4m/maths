import CardinalityEightSixteenTriplesManySevens
import CardinalityEightThreeSexticComplete

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- The eight-element weighted inequality for all families with at most fifteen triples. -/
theorem cardinalityWeighted_eight_at_most_fifteen_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 15) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  change T.card ≤ 15 at ht
  by_cases hE1 : E.card ≤ 1
  · exact cardinalityWeighted_eight_at_most_one_seven F U htop hU hsub hu hmin hE1
  have zt : (T.card : ℤ) ≤ 15 := by exact_mod_cast ht
  have mix (hb : 99*(T.card : ℤ) ≤ 375+289*(E.card : ℤ)-8*(E.card : ℤ)^2+
      23*(P.card : ℤ)+18*(S.card : ℤ)+2*((Q.card : ℤ)-10-2*E.card)^2) :=
    cardinalityWeighted_eight_quartic_sensitive_credit F U htop hU hsub hu hmin hb
  have dir (hb : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card) :=
    cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin hb
  have hq := eight_quartics_bounded_by_quintics F U hU hsub hu
  change 4*Q.card ≤ 56+10*P.card at hq
  by_cases hE : 3 ≤ E.card
  · exact cardinalityWeighted_eight_sixteen_triples_many_sevens F U htop hU hsub hu hmin (show T.card ≤ 16 by omega) hE
  have he2 : E.card = 2 := by omega
  by_cases hs3 : S.card ≤ 3
  · exact cardinalityWeighted_eight_at_most_three_sixes F U htop hU hsub hu hmin hs3
  by_cases hp4 : P.card ≤ 4
  · exact dir (by omega)
  by_cases hp5 : P.card ≤ 5
  · by_cases hs8 : S.card ≤ 8
    · have hqr := eight_refined_quartic_bound F U hU hsub hu hp5 hs8
      change 4*Q.card ≤ 60+6*P.card at hqr
      exact dir (by omega)
    · exact dir (by omega)
  by_cases hd : 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
  · exact dir hd
  have zq : (28 : ℤ) ≤ Q.card := by exact_mod_cast (show 28 ≤ Q.card by omega)
  have zp : (6 : ℤ) ≤ P.card := by exact_mod_cast (show 6 ≤ P.card by omega)
  have zs : (4 : ℤ) ≤ S.card := by exact_mod_cast (show 4 ≤ S.card by omega)
  apply mix
  rw [he2]
  norm_num
  nlinarith [sq_nonneg ((Q.card : ℤ)-28)]

#print axioms cardinalityWeighted_eight_at_most_fifteen_triples
end UnionClosedBoundary
