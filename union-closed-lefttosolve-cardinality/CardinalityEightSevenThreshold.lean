import CardinalityEightSevenSetCredit
import CardinalityEightEightTriplesTwoSixes
import CardinalityEightNoSeven

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

def sevenThreshold : ℕ → ℕ
  | 2 => 9 | 3 => 11 | 4 => 14 | 5 => 16 | 6 => 18 | 7 => 20 | _ => 21

/-- On eight vertices, two or more seven-sets force progressively larger
triple families in any counterexample. The threshold is explicit for each
possible number of seven-sets. -/
theorem cardinalityWeighted_eight_many_seven_sets
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (h2 : 2 ≤ (F.filter (fun A => A.card = 7)).card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤
      sevenThreshold (F.filter (fun A => A.card = 7)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  apply cardinalityWeighted_eight_seven_set_credit F U htop hU hsub hu hshort
  generalize hE : (F.filter (fun A => A.card = 7)).card = e at *
  have he8 : e ≤ 8 := by
    rw [← hE]
    calc
      _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
        mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
      _ = 8 := by rw [card_powersetCard,hU]; decide
  have ht : ((F.filter (fun A => A.card = 3)).card : ℤ) ≤
      (sevenThreshold e : ℤ) := by exact_mod_cast hT
  have hb : 99 * (sevenThreshold e : ℤ) ≤ 375 + 289 * (e : ℤ) - 8 * (e : ℤ)^2 := by
    rcases (show e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 ∨ e = 8 by omega) with h|h|h|h|h|h|h <;> rw [h] <;> decide
  exact (mul_le_mul_of_nonneg_left ht (by decide)).trans hb

/-- The only residual profile at eight triples has exactly one seven-set
and at most one six-set. -/
theorem cardinalityWeighted_eight_eight_triples_residual
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 8)
    (hres : (F.filter (fun A => A.card = 7)).card ≠ 1 ∨
      2 ≤ (F.filter (fun A => A.card = 6)).card) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  let S := F.filter (fun A => A.card = 7)
  let B := F.filter (fun A => A.card = 6)
  by_cases htwo : 2 ≤ S.card
  · apply cardinalityWeighted_eight_many_seven_sets F U htop hU hsub hu hshort htwo
    have he8 : S.card ≤ 8 := by
      calc
        _ ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
          mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
        _ = 8 := by rw [card_powersetCard,hU]; decide
    have leThresh : 8 ≤ sevenThreshold S.card := by
      rcases (show S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 ∨
          S.card = 6 ∨ S.card = 7 ∨ S.card = 8 by omega) with h|h|h|h|h|h|h <;> rw [h] <;> decide
    exact hT.trans leThresh
  by_cases hzero : S.card = 0
  · exact cardinalityWeighted_eight_no_seven F U htop hU hsub hu hshort
      (fun A ha hA => notMem_empty A (card_eq_zero.mp hzero ▸ mem_filter.mpr ⟨ha,hA⟩))
  have h1 : S.card = 1 := by omega
  have hb : 2 ≤ B.card := hres.resolve_left (fun h => h h1)
  obtain ⟨C,hC⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hbF,e,heF,hbe⟩ := one_lt_card.mp (show 1 < B.card by omega)
  exact cardinalityWeighted_eight_eight_triples_with_two_sixes_and_seven F U b e C
    htop hU (mem_filter.mp hbF).1 (mem_filter.mp hbF).2 (mem_filter.mp heF).1
    (mem_filter.mp heF).2 hbe (mem_filter.mp hC).1 (mem_filter.mp hC).2 hsub hu hshort hT

#print axioms cardinalityWeighted_eight_eight_triples_residual
#print axioms cardinalityWeighted_eight_many_seven_sets

end UnionClosedBoundary
