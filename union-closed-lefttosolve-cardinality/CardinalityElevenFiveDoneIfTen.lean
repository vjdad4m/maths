import CardinalityElevenFiveCompleteOutsideCube
import CardinalityElevenFiveRestrictedFrontier

namespace UnionClosedBoundary
open Finset FiniteMask
variable {V : Type*} [DecidableEq V]

/-- Every eleven-point family with exactly five ten-element members:
all omission profiles are certified, using the ten-point theorem only
for cuts that really drop one point. -/
theorem cardinalityWeighted_eleven_exactly_five_given_ten
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (five : (F.filter (fun A => A.card=10)).card=5)
    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  apply cardinalityWeighted_eleven_five_reduce_to_cube F U htop hU hsub hu five
  intro E eq hmin
  rcases cardinalityWeighted_eleven_five_cube_restricted_frontier E htop hU hsub hu hmin eq small with h|h
  · exact h
  · obtain ⟨p,_,_,z⟩ := h
    have h0 : fiveCubeRemaining = [] := List.length_eq_zero_iff.mp fiveCubeRemaining_count
    rw [h0] at z
    exact (List.not_mem_nil z).elim

#print axioms cardinalityWeighted_eleven_exactly_five_given_ten
end UnionClosedBoundary
