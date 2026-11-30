import CardinalityClosedMaskTransport
namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def commonTriangleGates : Finset (Fin 4) := decodeSubset 4 7
def commonTriangleGenerators : Finset (Finset (Fin 4)) :=
  ({11,13,14}:Finset ℕ).image (decodeSubset 4)
def commonTriangleMasks : Finset ℕ := {0,11,13,14,15}
def commonTriangleBoard : Finset ℕ := {0,1,2,3,4,5,6,7,11,13,14,15}
def commonTriangleOrdinaryScore (a : ℕ) : ℤ := 2*((decodeSubset 4 a).card:ℤ)-4
def commonTriangleWeightedScore (a : ℕ) : ℤ :=
  commonTriangleOrdinaryScore a*((decodeSubset 4 a).card:ℤ)-(4-(decodeSubset 4 a).card)

theorem commonTriangle_gates : (range 8).image (decodeSubset 4)=commonTriangleGates.powerset := by decide
theorem commonTriangle_generated :
    generatedFamily commonTriangleGenerators=commonTriangleMasks.image (decodeSubset 4) := by decide
theorem commonTriangle_cover : maskUnionProduct (range 8) commonTriangleMasks⊆commonTriangleBoard := by decide
theorem commonTriangle_bounded : ∀ a∈commonTriangleBoard,a<2^4 := by decide
theorem commonTriangle_masks_bounded : ∀ a∈commonTriangleMasks,a<2^4 := by decide
theorem commonTriangle_closed : ∀ a∈commonTriangleMasks,∀ b∈commonTriangleMasks,a|||b∈commonTriangleMasks := by decide

def commonTriangleWeightedEdges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,11,4⟩,⟨1,11,1⟩,⟨1,13,4⟩,⟨2,14,5⟩,
  ⟨3,15,2⟩,⟨4,13,1⟩,⟨4,15,4⟩,⟨5,15,2⟩,
  ⟨6,15,2⟩}
theorem commonTriangleWeighted_row :
    ∀ a∈commonTriangleBoard,signedImageDeficit (commonTriangleWeightedScore a)≤outgoingCredit commonTriangleWeightedEdges a := by decide
theorem commonTriangleWeighted_col :
    ∀ a∈commonTriangleBoard,incomingCredit commonTriangleWeightedEdges a≤max 0 (commonTriangleWeightedScore a) := by decide
theorem commonTriangleWeighted_edge :
    ∀ e∈commonTriangleWeightedEdges,∃ b∈commonTriangleMasks,e.source|||b=e.target := by decide

def commonTriangleOrdinaryEdges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,11,2⟩,⟨0,13,2⟩,⟨1,15,2⟩,⟨2,14,2⟩,
  ⟨4,15,2⟩}
theorem commonTriangleOrdinary_row :
    ∀ a∈commonTriangleBoard,signedImageDeficit (commonTriangleOrdinaryScore a)≤outgoingCredit commonTriangleOrdinaryEdges a := by decide
theorem commonTriangleOrdinary_col :
    ∀ a∈commonTriangleBoard,incomingCredit commonTriangleOrdinaryEdges a≤max 0 (commonTriangleOrdinaryScore a) := by decide
theorem commonTriangleOrdinary_edge :
    ∀ e∈commonTriangleOrdinaryEdges,∃ b∈commonTriangleMasks,e.source|||b=e.target := by decide

end UnionClosedBoundary
