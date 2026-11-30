import CardinalityPathMaskData

namespace UnionClosedBoundary
open Finset

set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pathOrdinaryEdges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,103,3⟩,⟨0,123,4⟩,⟨1,89,1⟩,⟨1,101,1⟩,
  ⟨1,123,1⟩,⟨1,125,2⟩,⟨2,90,1⟩,⟨2,102,1⟩,
  ⟨2,126,3⟩,⟨3,91,3⟩,⟨4,39,1⟩,⟨4,92,1⟩,
  ⟨4,124,3⟩,⟨5,93,3⟩,⟨6,94,3⟩,⟨7,95,1⟩,
  ⟨8,43,1⟩,⟨8,108,1⟩,⟨8,111,3⟩,⟨9,109,3⟩,
  ⟨10,110,3⟩,⟨11,111,1⟩,⟨12,47,3⟩,⟨13,111,1⟩,
  ⟨14,126,1⟩,⟨16,51,1⟩,⟨16,116,1⟩,⟨16,119,3⟩,
  ⟨17,117,3⟩,⟨18,118,3⟩,⟨19,119,1⟩,⟨20,55,3⟩,
  ⟨21,119,1⟩,⟨22,126,1⟩,⟨24,59,3⟩,⟨25,125,1⟩,
  ⟨26,127,1⟩,⟨28,63,1⟩,⟨35,127,1⟩,⟨88,127,1⟩,
  ⟨100,127,1⟩}

theorem pathOrdinary_promotes :
    ∀ e∈pathOrdinaryEdges,∃ b∈pathModuleMasks,e.source|||b=e.target := by
  decide

theorem pathOrdinary_row :
    ∀ a∈pathMaskBoard,signedImageDeficit (pathOrdinaryMaskScore a)≤outgoingCredit pathOrdinaryEdges a := by
  decide

theorem pathOrdinary_column :
    ∀ a∈pathMaskBoard,incomingCredit pathOrdinaryEdges a≤max 0 (pathOrdinaryMaskScore a) := by
  decide

#print axioms pathOrdinary_row
#print axioms pathOrdinary_column
#print axioms pathOrdinary_promotes
end UnionClosedBoundary
