import CardinalitySparseRankAudit

namespace UnionClosedBoundary.SparseRankAudit
open Finset EightOneSeven
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem no_marked_small_quintic_eleven :
    searchSparse 2 3 56 9 candidates [7,25] [31] [] = false := by decide +kernel

theorem marked_small_quintic_bound (M R : Finset ℕ)
    (hu : ∀ a ∈ M, ∀ b ∈ M, a ||| b ∈ M)
    (h5 : (M.filter (fun a => width a = 5)).card ≤ 2)
    (h6 : (M.filter (fun a => width a = 6)).card ≤ 3)
    (hM : marked ⊆ M) (hR : ∀ a ∈ R, a ∈ candidates ∧ a ∈ M) (hn : R.card = 9) : False := by
  have hm7 : (7 : ℕ) ∈ M := hM (by decide +kernel)
  have hm25 : (25 : ℕ) ∈ M := hM (by decide +kernel)
  have hm31 : (31 : ℕ) ∈ M := hu 7 hm7 25 hm25
  have hz := searchSparse_complete M 2 3 hu h5 h6 56 9 candidates [7,25] [31] [] R
    (by decide +kernel) hR hn (by intro a ha; simp at ha; rcases ha with rfl|rfl <;> assumption)
    ⟨by decide +kernel,by intro a ha; simp at ha; subst a; exact ⟨hm31,by decide +kernel⟩⟩
    ⟨by simp,by simp⟩
  rw [no_marked_small_quintic_eleven] at hz
  contradiction

#print axioms marked_small_quintic_bound
end UnionClosedBoundary.SparseRankAudit
