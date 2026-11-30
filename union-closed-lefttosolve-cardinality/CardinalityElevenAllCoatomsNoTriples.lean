import CardinalityElevenEncoding
import CardinalityElevenReplayNoTriples

namespace UnionClosedBoundary.FiniteMask
open Finset NineMask
set_option maxRecDepth 55000
set_option maxHeartbeats 35000000
set_option synthInstance.maxHeartbeats 3500000

theorem elevenAllTenSetsBoard :
    ∀ s∈elevenBoardsWithCoatoms 11, s=cardinalityElevenReplayNoTriplesShape := by
  decide +kernel

theorem noTriplesBoard_fixed :
    ∀ p∈cardinalityElevenReplayNoTriplesFix0, p.2=false ∧ rank 11 p.1=3 := by
  decide +kernel

/-- On eleven points, every family containing all ten-element sets but
no triple satisfies the cardinality-weighted inequality. -/
theorem cardinalityWeighted_eleven_all_coatoms_no_triples
    {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11)
    (hsub : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (all : (F.filter (fun A => A.card=10)).card=11)
    (noTriples : ∀ A∈F,A.card≠3) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  apply cardinalityWeighted_eleven_by_profiles F U htop hU hsub hu 11 all
  intro E em hmin
  classical
  by_contra! fail
  have neg (y : V) : score F y<0 :=
    lt_of_not_ge (fun h => (not_le_of_gt (fail y)) ((score_nonneg_iff F y).mp h))
  refine strongShapeUnsat_sound F U hsub hu hmin _ _ neg cardinalityElevenReplayNoTriplesNode0
    E (elevenAllTenSetsBoard E.shape em) ?_
  intro a b t
  obtain ⟨rfl,rk⟩ := noTriplesBoard_fixed (a,b) t
  change (if a∈F.image E.f then (1:ℤ) else 0)=0
  refine if_neg ?_
  intro im
  obtain ⟨A,aF,eq⟩ := mem_image.mp im
  have h := E.rank A (hsub A aF)
  change rank 11 (E.f A)=A.card at h
  rw [eq,rk] at h
  exact noTriples A aF h.symm

#print axioms cardinalityWeighted_eleven_all_coatoms_no_triples
end UnionClosedBoundary.FiniteMask
