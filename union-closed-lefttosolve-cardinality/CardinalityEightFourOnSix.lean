import CardinalityRankFourTransfer
import CardinalityRankFourOrbitCover
import CardinalityRankFourOrbitLaws

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Eight distinct four-element members on a six-point support
force a weighted witness, irrespective of exterior points. -/
theorem cardinalityWeighted_eight_four_members_on_six
    (F : Finset (Finset V)) (T : Finset V) (six : T.card=6)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (dense : 8≤((T.powersetCard 4).filter (·∈F)).card) :
    ∃ x∈T,0≤score F x :=
  cardinalityWeighted_eight_four_members_on_six_of_certificates rankFourCoveredCode rankFourOrbitLaw
    F T six cl dense

/-- The same local forcing with arbitrary, possibly unequal tied
blocks instead of individual coordinates. -/
theorem cardinalityWeighted_eight_four_tied_members_on_six
    (F : Finset (Finset V)) (T : Finset V) (six : T.card=6)
    (B : V→Finset V) (rep : ∀ x∈T,x∈B x) (dis : (↑T : Set V).PairwiseDisjoint B)
    (cl : ∀ A∈F,∀ C∈F,A∪C∈F)
    (tied : ∀ A∈F,∀ x∈T,(x∈A→B x⊆A) ∧ (x∉A→Disjoint A (B x)))
    (dense : 8≤((T.powersetCard 4).filter (fun A => A.biUnion B∈F)).card) :
    ∃ x∈T,0≤score F x :=
  cardinalityWeighted_eight_four_tied_members_on_six_of_certificates rankFourCoveredCode rankFourOrbitLaw
    F T six B rep dis cl tied dense

#print axioms cardinalityWeighted_eight_four_members_on_six
#print axioms cardinalityWeighted_eight_four_tied_members_on_six
end UnionClosedBoundary
