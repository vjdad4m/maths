import CardinalityEightIncidenceDense4
import CardinalityEightIncidenceDense5
import CardinalityEightIncidenceDense6
import CardinalityEightIncidenceWide7
import CardinalityEightIncidenceWide8

namespace UnionClosedBoundary
open Finset EightDenseIncidence
variable {V : Type*} [DecidableEq V]

/-- The incidence inequalities suffice unconditionally for the denser
upper-rank regions, including all families with seven or eight sevens. -/
theorem cardinalityWeighted_eight_dense_incidence
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hdense :
      let e := (F.filter (fun A => A.card = 7)).card
      let s := (F.filter (fun A => A.card = 6)).card
      7 ≤ e ∨ (e = 6 ∧ 5 ≤ s) ∨ (e = 5 ∧ 7 ≤ s) ∨ (e = 4 ∧ 9 ≤ s)) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let T := F.filter (fun A => A.card = 3)
  let Q := F.filter (fun A => A.card = 4)
  let P := F.filter (fun A => A.card = 5)
  let S := F.filter (fun A => A.card = 6)
  let E := F.filter (fun A => A.card = 7)
  change 7 ≤ E.card ∨ (E.card = 6 ∧ 5 ≤ S.card) ∨
    (E.card = 5 ∧ 7 ≤ S.card) ∨ (E.card = 4 ∧ 9 ≤ S.card) at hdense
  by_cases hl : S.card ≤ 3
  · exact cardinalityWeighted_eight_at_most_three_sixes F U htop hU hsub hu hmin hl
  by_cases ht0 : T.card = 0
  · exact cardinalityWeighted_eight_at_most_fourteen_triples F U htop hU hsub hu hmin (show T.card ≤ 14 by omega)
  have maxRank (r : ℕ) : (F.filter (fun A => A.card = r)).card ≤ (8 : ℕ).choose r := by
    calc
      _ ≤ (U.powersetCard r).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub _ (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = _ := by rw [card_powersetCard,hU]
  have ht : T.card ≤ 56 := maxRank 3
  have hq : Q.card ≤ 70 := maxRank 4
  have he8 : E.card ≤ 8 := maxRank 7
  have hS4 : (4 : ℤ) ≤ S.card := by exact_mod_cast (show 4 ≤ S.card by omega)
  have hHard :
      0 ≤ direct E.card S.card T.card Q.card + 7*(P.card : ℤ) ∨
      0 ≤ mixed E.card S.card T.card Q.card + 23*(P.card : ℤ) := by
    rcases hdense with hW|h6|h5|h4
    · have hC : wideOK E.card T.card Q.card := by
        rcases (show E.card = 7 ∨ E.card = 8 by omega) with h|h
        · rw [h]; exact certificateWide7 _ _ ht hq
        · rw [h]; exact certificateWide8 _ _ ht hq
      have pc := eight_triples_pair_budget F U hU hsub hu
      change T.card*(T.card-1) ≤ 12*Q.card+30*P.card+20*S.card at pc
      have p' : ((T.card*(T.card-1) : ℕ) : ℤ) ≤
          12*(Q.card : ℤ)+30*(P.card : ℤ)+20*(S.card : ℤ) := by exact_mod_cast pc
      rw [Nat.cast_mul,Int.ofNat_sub (show 1 ≤ T.card by omega)] at p'
      norm_num only [Nat.cast_one] at p'
      rcases hC with h|h
      · left
        dsimp [direct] at h ⊢
        omega
      · right
        dsimp [mixed] at h ⊢
        omega
    · have closed : denseOK E.card 5 T.card Q.card := by
        rw [h6.1]
        exact certificateDense6 _ _ ht hq
      have inc := eight_triple_quintic_sextic_incidence F U hU hsub hu
      change 10*T.card ≤ 224+6*P.card ∧ T.card ≤ 28+S.card at inc
      have finc : 10*(T.card : ℤ) ≤ 224+6*(P.card : ℤ) := by exact_mod_cast inc.1
      have sinc : (T.card : ℤ) ≤ 28+(S.card : ℤ) := by exact_mod_cast inc.2
      have hs : (5 : ℤ) ≤ S.card := by exact_mod_cast h6.2
      have mx : max (5 : ℤ) ((T.card : ℤ)-28) ≤ S.card := max_le hs (by omega)
      rcases closed with h|h
      · left; dsimp [direct] at h ⊢; omega
      · right; dsimp [mixed] at h ⊢; omega
    · have closed : denseOK E.card 7 T.card Q.card := by
        rw [h5.1]
        exact certificateDense5 _ _ ht hq
      have inc := eight_triple_quintic_sextic_incidence F U hU hsub hu
      change 10*T.card ≤ 224+6*P.card ∧ T.card ≤ 28+S.card at inc
      have finc : 10*(T.card : ℤ) ≤ 224+6*(P.card : ℤ) := by exact_mod_cast inc.1
      have sinc : (T.card : ℤ) ≤ 28+(S.card : ℤ) := by exact_mod_cast inc.2
      have hs : (7 : ℤ) ≤ S.card := by exact_mod_cast h5.2
      have mx : max (7 : ℤ) ((T.card : ℤ)-28) ≤ S.card := max_le hs (by omega)
      rcases closed with h|h
      · left; dsimp [direct] at h ⊢; omega
      · right; dsimp [mixed] at h ⊢; omega
    · have closed : denseOK E.card 9 T.card Q.card := by
        rw [h4.1]
        exact certificateDense4 _ _ ht hq
      have inc := eight_triple_quintic_sextic_incidence F U hU hsub hu
      change 10*T.card ≤ 224+6*P.card ∧ T.card ≤ 28+S.card at inc
      have finc : 10*(T.card : ℤ) ≤ 224+6*(P.card : ℤ) := by exact_mod_cast inc.1
      have sinc : (T.card : ℤ) ≤ 28+(S.card : ℤ) := by exact_mod_cast inc.2
      have hs : (9 : ℤ) ≤ S.card := by exact_mod_cast h4.2
      have mx : max (9 : ℤ) ((T.card : ℤ)-28) ≤ S.card := max_le hs (by omega)
      rcases closed with h|h
      · left; dsimp [direct] at h ⊢; omega
      · right; dsimp [mixed] at h ⊢; omega
  rcases hHard with d|m
  · apply cardinalityWeighted_eight_direct_rank_credit F U htop hU hsub hmin
    change 11*T.card+4*Q.card ≤ 63+7*P.card+22*S.card+41*E.card
    unfold direct at d
    omega
  · apply cardinalityWeighted_eight_quartic_sensitive_credit F U htop hU hsub hu hmin
    change 99*(T.card : ℤ) ≤ 375+289*(E.card : ℤ)-8*(E.card : ℤ)^2+
      23*(P.card : ℤ)+18*(S.card : ℤ)+2*((Q.card : ℤ)-10-2*E.card)^2
    unfold mixed at m
    omega

#print axioms cardinalityWeighted_eight_dense_incidence
end UnionClosedBoundary
