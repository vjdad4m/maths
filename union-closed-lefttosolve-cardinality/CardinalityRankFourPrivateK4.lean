import CardinalityGeneratedTiedExpansion
import CardinalityTiedRankFourK4Board

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- A private complete graph on four generators with one gate
on each generator forces a witness. The internal six points
and the four gates may represent arbitrary tied blocks. -/
theorem cardinalityWeighted_tied_rank_four_private_K4
    (D₀ : TiedExpansion V) (f : Fin 10↪V) (E : Finset (Finset V))
    (fD : ∀ i,f i∈D₀.index)
    (subH : (E∪familyMap f privateRankFourK4ModuleGenerators).biUnion id⊆D₀.index)
    (outside : ∀ A∈E,A∩((univ:Finset (Fin 10)).map f)⊆privateRankFourK4ModuleGates.map f) :
    ∃ z∈((univ:Finset (Fin 10)).map f),
      0≤score (D₀.family (E∪familyMap f privateRankFourK4ModuleGenerators)) z :=
  generated_tied_private_module_on_board D₀ f E privateRankFourK4ModuleGenerators
    privateRankFourK4ModuleGates privateRankFourK4Weights 0 (by decide)
    fD subH outside privateRankFourK4_tied_board_law

#print axioms cardinalityWeighted_tied_rank_four_private_K4
end UnionClosedBoundary
