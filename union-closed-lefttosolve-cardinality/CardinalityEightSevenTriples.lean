import CardinalityEightNoSeven
import CardinalityEightSevenNoSix
import CardinalityEightSevenDoubleCredit

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- On eight elements, every union-closed family with no singleton or pair
and at most seven triple members satisfies the cardinality-weighted bound. -/
theorem cardinalityWeighted_eight_at_most_seven_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U)
    (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hshort : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (hT : (F.filter (fun A => A.card = 3)).card ≤ 7) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  classical
  by_cases h7 : ∃ C ∈ F, C.card = 7
  · obtain ⟨C,hcF,hc⟩ := h7
    by_cases h6 : ∃ B ∈ F, B.card = 6
    · obtain ⟨B,hbF,hb⟩ := h6
      exact cardinalityWeighted_eight_seven_triples_with_six_and_seven F U B C htop hU
        hbF hb hcF hc hsub hu hshort hT
    let E := F.filter (fun A => A.card = 7)
    by_cases hel : E.card ≤ 1
    · exact cardinalityWeighted_eight_seven_triples_no_six F U C htop hU hcF hc hsub hu hshort hT
        (fun A ha hA => h6 ⟨A,ha,hA⟩)
        (fun A ha hA => card_le_one.mp hel _ (mem_filter.mpr ⟨ha,hA⟩) _
          (mem_filter.mpr ⟨hcF,hc⟩))
    apply cardinalityWeighted_eight_seven_set_credit F U htop hU hsub hu hshort
    have ht : ((F.filter (fun A => A.card = 3)).card : ℤ) ≤ 7 := by exact_mod_cast hT
    have he8 : E.card ≤ 8 := by
      calc
        E.card ≤ (U.powersetCard 7).card := card_le_card (fun A hA =>
          mem_powersetCard.mpr ⟨hsub A (mem_filter.mp hA).1,(mem_filter.mp hA).2⟩)
        _ = 8 := by rw [card_powersetCard,hU]; decide
    have h2 : (2 : ℤ) ≤ E.card := by exact_mod_cast (show 2 ≤ E.card by omega)
    have h8 : (E.card : ℤ) ≤ 8 := by exact_mod_cast he8
    change 99 * _ ≤ 375 + 289*(E.card : ℤ) - 8*(E.card : ℤ)^2
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h8)]
  · exact cardinalityWeighted_eight_no_seven F U htop hU hsub hu hshort
      (fun A ha hA => h7 ⟨A,ha,hA⟩)

#print axioms cardinalityWeighted_eight_at_most_seven_triples
end UnionClosedBoundary
