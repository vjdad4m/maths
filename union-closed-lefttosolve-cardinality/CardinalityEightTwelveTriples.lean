import CardinalityEightTwelveTriplesResidual
import CardinalityEightSparseTriples

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Every eight-point family with at most twelve triples satisfies the weighted inequality. -/
theorem cardinalityWeighted_eight_at_most_twelve_triples
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U ∈ F) (hU : U.card = 8)
    (hsub : ∀ A ∈ F, A ⊆ U) (hu : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hmin : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (ht : (F.filter (fun A => A.card = 3)).card ≤ 12) :
    ∃ k : V, (∑ A ∈ F.filter (fun A => k ∉ A), (A.card + 1)) ≤
      ∑ A ∈ F.filter (fun A => k ∈ A), A.card := by
  by_cases h : (F.filter (fun A => A.card = 5)).card ≤ 3 ∧ (F.filter (fun A => A.card = 6)).card ≤ 2
  · exact cardinalityWeighted_eight_at_most_ten_triples F U htop hU hsub hu hmin
      (eight_sparse_large_ranks_triple_cap F U hU hsub hu h.1 h.2)
  · apply cardinalityWeighted_eight_twelve_triples_residual F U htop hU hsub hu hmin ht
    intro he
    apply h
    rcases he.2 with ⟨hs,hf⟩|⟨hs,hf⟩
    · exact ⟨hf,by omega⟩
    · exact ⟨by omega,by omega⟩

#print axioms cardinalityWeighted_eight_at_most_twelve_triples
end UnionClosedBoundary
