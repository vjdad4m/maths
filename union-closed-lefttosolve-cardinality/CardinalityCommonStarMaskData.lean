import CardinalityClosedMaskTransport
namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def commonStarGates : Finset (Fin 5) := decodeSubset 5 7
def commonStarGenerators : Finset (Finset (Fin 5)) :=
  ({25,26,28}:Finset ℕ).image (decodeSubset 5)
def commonStarMasks : Finset ℕ := {0,25,26,27,28,29,30,31}
def commonStarBoard : Finset ℕ := {0,1,2,3,4,5,6,7,25,26,27,28,
  29,30,31}
def commonStarOrdinaryScore (a : ℕ) : ℤ := 2*((decodeSubset 5 a).card:ℤ)-5
def commonStarWeightedScore (a : ℕ) : ℤ :=
  commonStarOrdinaryScore a*((decodeSubset 5 a).card:ℤ)-(5-(decodeSubset 5 a).card)

theorem commonStar_gates : (range 8).image (decodeSubset 5)=commonStarGates.powerset := by decide
theorem commonStar_generated :
    generatedFamily commonStarGenerators=commonStarMasks.image (decodeSubset 5) := by decide
theorem commonStar_cover : maskUnionProduct (range 8) commonStarMasks⊆commonStarBoard := by decide
theorem commonStar_bounded : ∀ a∈commonStarBoard,a<2^5 := by decide
theorem commonStar_masks_bounded : ∀ a∈commonStarMasks,a<2^5 := by decide
theorem commonStar_closed : ∀ a∈commonStarMasks,∀ b∈commonStarMasks,a|||b∈commonStarMasks := by decide

def commonStarWeightedEdges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,25,1⟩,⟨0,26,1⟩,⟨0,27,3⟩,⟨1,27,7⟩,
  ⟨2,27,1⟩,⟨2,30,6⟩,⟨3,31,5⟩,⟨4,28,1⟩,
  ⟨4,29,6⟩,⟨5,29,5⟩,⟨6,30,5⟩}
theorem commonStarWeighted_row :
    ∀ a∈commonStarBoard,signedImageDeficit (commonStarWeightedScore a)≤outgoingCredit commonStarWeightedEdges a := by decide
theorem commonStarWeighted_col :
    ∀ a∈commonStarBoard,incomingCredit commonStarWeightedEdges a≤max 0 (commonStarWeightedScore a) := by decide
theorem commonStarWeighted_edge :
    ∀ e∈commonStarWeightedEdges,∃ b∈commonStarMasks,e.source|||b=e.target := by decide

def commonStarOrdinaryEdges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,25,1⟩,⟨0,26,1⟩,⟨0,27,3⟩,⟨1,29,3⟩,
  ⟨2,30,3⟩,⟨3,31,1⟩,⟨4,28,1⟩,⟨4,31,2⟩,
  ⟨5,31,1⟩,⟨6,31,1⟩}
theorem commonStarOrdinary_row :
    ∀ a∈commonStarBoard,signedImageDeficit (commonStarOrdinaryScore a)≤outgoingCredit commonStarOrdinaryEdges a := by decide
theorem commonStarOrdinary_col :
    ∀ a∈commonStarBoard,incomingCredit commonStarOrdinaryEdges a≤max 0 (commonStarOrdinaryScore a) := by decide
theorem commonStarOrdinary_edge :
    ∀ e∈commonStarOrdinaryEdges,∃ b∈commonStarMasks,e.source|||b=e.target := by decide

end UnionClosedBoundary
