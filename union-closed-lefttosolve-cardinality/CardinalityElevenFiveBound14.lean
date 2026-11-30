import CardinalityElevenFiveBound14At3

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

private theorem pattern14_witness_only :
    ∀ i : Fin 11, (∑ a∈fiveBoundAt3_14Upper, singletonMaskScore i a) < 0 → i=3 :=
  by decide +kernel

/-- One previously difficult large-block pattern reduces to the proved
ten-point theorem and an exact lower-witness certificate. -/
theorem cardinalityWeighted_eleven_five_canonical_bound_14
    {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) (hsub : ∀ A∈F,A⊆U)
    (htop : U∈F) (hU : U.card=11)
    (hu : ∀ A∈F, ∀ B∈F,A∪B∈F)
    (hmin : ∀ A∈F,A.Nonempty → 3≤A.card) (sh : E.shape=fiveCubeShape)
    (p : MaskRewire 11) (perm : p∈fiveCubePermutations)
    (pat : ((F.image E.f).filter (fun a => a.testBit 4=true)).image (rewireMask p)=fiveBoundAt3_14Upper)
    (small : ∀ G : Finset (Finset V), (∃ A∈G,A.Nonempty) →
      (∀ A∈G,∀ B∈G,A∪B∈G) → (G.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈G.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈G.filter (fun A => x∈A), A.card) :
    ∃ y : V, (∑ A∈F.filter (fun A => y∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => y∈A), A.card := by
  refine cardinalityWeighted_eleven_five_cube_of_witness_certs E hsub htop hU hu hmin sh
    p perm _ pat _ fiveBoundAt3_14Values small ?_
  intro i h
  have e := pattern14_witness_only i h
  subst i
  exact fiveBoundAt3_14WitnessCertified

#print axioms cardinalityWeighted_eleven_five_canonical_bound_14
end UnionClosedBoundary.FiniteMask
