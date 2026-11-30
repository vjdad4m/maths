import CardinalityStableBoardTransport

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def privateRankFourK4ModuleGenerators : Finset (Finset (Fin 10)) :=
  ({71,153,298,564} : Finset ℕ).image (decodeSubset 10)
def privateRankFourK4ModuleGates : Finset (Fin 10) := decodeSubset 10 960
def privateRankFourK4Weights (i : Fin 10) : ℕ := if i.val=0 then 1 else if i.val=1 then 1 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else if i.val=5 then 1 else if i.val=6 then 1 else if i.val=7 then 1 else if i.val=8 then 1 else 1
def privateRankFourK4ModuleMoves : Finset ℕ := {0,71,153,223,298,367,443,511,564,631,701,767,830,895,959,1023}
def privateRankFourK4ModuleBoard : Finset ℕ := {0,64,71,128,153,192,199,217,223,256,298,320,327,362,367,384,409,426,443,448,455,473,479,490,495,507,511,512,564,576,583,628,631,640,665,692,701,704,711,729,735,756,759,765,767,768,810,820,830,832,839,874,879,884,887,894,895,896,921,938,948,955,957,958,959,960,967,985,991,1002,1007,1012,1015,1019,1021,1022,1023}

private theorem privateRankFourK4_generated :
    generatedFamily privateRankFourK4ModuleGenerators=privateRankFourK4ModuleMoves.image (decodeSubset 10) := by decide

private theorem privateRankFourK4_board :
    disjointFamilyProduct privateRankFourK4ModuleGates.powerset (generatedFamily privateRankFourK4ModuleGenerators)=
      privateRankFourK4ModuleBoard.image (decodeSubset 10) := by decide

private theorem privateRankFourK4_bounds : ∀ a∈privateRankFourK4ModuleBoard,a<2^10 := by decide

private def privateRankFourK4OrdinaryEdges : Finset (LocalCreditEdge ℕ) := {⟨0,223,4⟩,⟨0,367,4⟩,⟨0,443,2⟩,⟨64,507,6⟩,⟨64,511,2⟩,⟨71,511,2⟩,⟨128,443,2⟩,⟨128,495,6⟩,⟨153,511,2⟩,⟨192,490,2⟩,⟨192,511,2⟩,⟨192,756,2⟩,⟨256,479,6⟩,⟨256,830,2⟩,⟨298,830,2⟩,⟨320,473,2⟩,⟨320,884,2⟩,⟨320,887,2⟩,⟨384,455,2⟩,⟨384,948,2⟩,⟨384,957,2⟩,⟨448,1012,4⟩,⟨512,631,4⟩,⟨512,701,4⟩,⟨564,767,2⟩,⟨576,729,2⟩,⟨576,735,4⟩,⟨640,711,2⟩,⟨640,735,2⟩,⟨640,759,2⟩,⟨704,759,4⟩,⟨768,839,2⟩,⟨768,879,4⟩,⟨832,874,2⟩,⟨832,879,2⟩,⟨896,921,2⟩,⟨896,938,2⟩,⟨960,967,2⟩}

private theorem privateRankFourK4Ordinary_law (J : Finset (Finset (Fin 10)))
    (sub : J⊆privateRankFourK4ModuleBoard.image (decodeSubset 10))
    (stable : ∀ A∈J,∀ b∈privateRankFourK4ModuleMoves,A∪decodeSubset 10 b∈J) :
    0≤∑ A∈J,maskWeightedOrdinary privateRankFourK4Weights A := by
  apply stable_board_sparse_budget 10 privateRankFourK4ModuleBoard privateRankFourK4ModuleMoves
    (maskWeightedOrdinary privateRankFourK4Weights) privateRankFourK4_bounds privateRankFourK4OrdinaryEdges
  · decide
  · decide
  · decide
  · decide
  · exact sub
  · exact stable

private def privateRankFourK4WeightedEdges : Finset (LocalCreditEdge ℕ) := {⟨0,223,10⟩,⟨64,223,15⟩,⟨64,367,2⟩,⟨71,367,14⟩,⟨128,443,17⟩,⟨153,443,8⟩,⟨153,511,6⟩,⟨192,490,8⟩,⟨192,495,12⟩,⟨199,495,5⟩,⟨217,507,5⟩,⟨256,367,9⟩,⟨256,479,8⟩,⟨298,511,14⟩,⟨320,473,8⟩,⟨320,479,12⟩,⟨327,479,5⟩,⟨362,507,5⟩,⟨384,455,8⟩,⟨384,479,12⟩,⟨409,479,5⟩,⟨426,495,5⟩,⟨448,479,4⟩,⟨448,495,15⟩,⟨512,631,17⟩,⟨564,631,8⟩,⟨564,701,6⟩,⟨576,729,8⟩,⟨576,735,12⟩,⟨583,735,5⟩,⟨628,765,5⟩,⟨640,701,19⟩,⟨640,711,1⟩,⟨665,735,5⟩,⟨692,759,5⟩,⟨704,711,7⟩,⟨704,735,12⟩,⟨768,830,20⟩,⟨810,830,5⟩,⟨820,887,5⟩,⟨832,839,8⟩,⟨832,874,8⟩,⟨832,879,3⟩,⟨896,921,8⟩,⟨896,938,8⟩,⟨896,948,3⟩,⟨960,967,14⟩}

private theorem privateRankFourK4Weighted_law (J : Finset (Finset (Fin 10)))
    (sub : J⊆privateRankFourK4ModuleBoard.image (decodeSubset 10))
    (stable : ∀ A∈J,∀ b∈privateRankFourK4ModuleMoves,A∪decodeSubset 10 b∈J) :
    0≤∑ A∈J,maskWeightedIntrinsic privateRankFourK4Weights A := by
  apply stable_board_sparse_budget 10 privateRankFourK4ModuleBoard privateRankFourK4ModuleMoves
    (maskWeightedIntrinsic privateRankFourK4Weights) privateRankFourK4_bounds privateRankFourK4WeightedEdges
  · decide
  · decide
  · decide
  · decide
  · exact sub
  · exact stable

theorem privateRankFourK4_tied_board_law (J : Finset (Finset (Fin 10)))
    (sub : J⊆disjointFamilyProduct privateRankFourK4ModuleGates.powerset (generatedFamily privateRankFourK4ModuleGenerators))
    (one : ∀ A∈J,∀ C∈privateRankFourK4ModuleGenerators,A∪C∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic privateRankFourK4Weights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary privateRankFourK4Weights A) := by
  have stable : ∀ A∈J,∀ b∈privateRankFourK4ModuleMoves,A∪decodeSubset 10 b∈J := by
    intro A a b bm
    apply stable_trace_generated J privateRankFourK4ModuleGenerators one A a
    rw [privateRankFourK4_generated]
    exact mem_image_of_mem _ bm
  rw [privateRankFourK4_board] at sub
  exact ⟨privateRankFourK4Weighted_law J sub stable,privateRankFourK4Ordinary_law J sub stable⟩

#print axioms privateRankFourK4_tied_board_law
end UnionClosedBoundary
