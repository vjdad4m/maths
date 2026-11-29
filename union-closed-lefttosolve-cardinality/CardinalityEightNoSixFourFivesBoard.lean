import CardinalityEightNoSixFourFivesBranch11
import CardinalityEightNoSixFourFivesB0
import CardinalityEightNoSixFourFivesB13
import CardinalityEightNoSixFourFivesB14
import CardinalityEightNoSixFourFivesB19
import CardinalityEightNoSixFourFivesB22
import CardinalityEightNoSixFourFivesB35
import CardinalityEightNoSixFourFivesB56
import CardinalityEightNoSixFourFivesB90

namespace UnionClosedBoundary.EightNoSixFourFives
open Finset EightOneSeven

theorem branch_reject (a : ℕ) (ha : a ∈ candidates) : branch a = false := by
  have hab : a < 256 := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp ha).1).1
  by_cases h0 : a < 11
  · exact branchB0 a ha (by omega) h0
  by_cases h1 : a = 11
  · simpa [h1] using branch11
  by_cases h2 : a < 14
  · exact branchB13 a ha (by omega) h2
  by_cases h3 : a < 19
  · exact branchB14 a ha (by omega) h3
  by_cases h4 : a < 22
  · exact branchB19 a ha (by omega) h4
  by_cases h5 : a < 35
  · exact branchB22 a ha (by omega) h5
  by_cases h6 : a < 56
  · exact branchB35 a ha (by omega) h6
  by_cases h7 : a < 90
  · exact branchB56 a ha (by omega) h7
  exact branchB90 a ha (by omega) hab

theorem marked_triple_bound (M R : Finset ℕ)
    (hu : ∀ a ∈ M, ∀ b ∈ M, a ||| b ∈ M)
    (h5 : (M.filter (fun a => width a = 5)).card ≤ 4)
    (h6 : (M.filter (fun a => width a = 6)).card ≤ 0)
    (hM : marked ⊆ M) (hR : ∀ a ∈ R, a ∈ candidates ∧ a ∈ M) (hn : R.card = 11) : False := by
  have hm7 : (7 : ℕ) ∈ M := hM (by decide +kernel)
  have hm25 : (25 : ℕ) ∈ M := hM (by decide +kernel)
  have hm31 : (31 : ℕ) ∈ M := hu 7 hm7 25 hm25
  have hd : R.Nonempty := card_pos.mp (by omega)
  let a := R.min' hd
  have ha : a ∈ R := min'_mem _ _
  have haM := (hR a ha).2
  have hc : ∀ b ∈ ([7,25] : List ℕ), b ∈ M := by
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl <;> assumption
  have hf : ledger M 5 [31] :=
    ⟨by decide +kernel,by intro b hb; simp at hb; subst b; exact ⟨hm31,by decide +kernel⟩⟩
  have hs : ledger M 6 [] := ⟨by simp,by simp⟩
  let f := addJoins 5 a [7,25] [31]
  let s := addJoins 6 a [7,25] []
  let cs := candidates.filter (fun b => decide (a < b) && canAdd [a,7,25] f s b)
  have hc' : ∀ b ∈ ([a,7,25] : List ℕ), b ∈ M := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hh
    · exact haM
    · exact hc b hh
  have hf' : ledger M 5 f := addJoins_ledger M hu _ _ haM _ _ hc hf
  have hs' : ledger M 6 s := addJoins_ledger M hu _ _ haM _ _ hc hs
  have can_adjoin (v : ℕ) (hv : v ∈ M) : canAdd [a,7,25] f s v = true :=
    decide_eq_true_eq.mpr ⟨
      (ledger_length _ _ _ (addJoins_ledger M hu 5 v hv _ _ hc' hf')).trans h5,
      (ledger_length _ _ _ (addJoins_ledger M hu 6 v hv _ _ hc' hs')).trans h6⟩
  have hm (b : ℕ) (hb : b ∈ R.erase a) : b ∈ cs ∧ b ∈ M := by
    obtain ⟨hba,hbR⟩ := mem_erase.mp hb
    obtain ⟨hbc,hbM⟩ := hR b hbR
    have hl : a < b := lt_of_le_of_ne (min'_le R b hbR) hba.symm
    exact ⟨List.mem_filter.mpr ⟨hbc,Bool.and_eq_true_iff.mpr ⟨decide_eq_true_eq.mpr hl,can_adjoin b hbM⟩⟩,hbM⟩
  have hlen : cs.length ≤ 56 := (List.length_filter_le ..).trans (by decide +kernel)
  have hn' : (R.erase a).card = 10 := by rw [card_erase_of_mem ha,hn]
  have hz := searchSparse_complete M hu h5 h6 56 10 cs [a,7,25] f s (R.erase a)
    hlen hm hn' hc' hf' hs'
  change branch a = true at hz
  rw [branch_reject a (hR a ha).1] at hz
  contradiction

#print axioms marked_triple_bound
end UnionClosedBoundary.EightNoSixFourFives
