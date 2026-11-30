import CardinalityPathMaskData

namespace UnionClosedBoundary
open Finset

set_option maxRecDepth 40000
set_option maxHeartbeats 0

def pathWeightedEdges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,103,7⟩,⟨1,89,1⟩,⟨1,101,1⟩,⟨1,103,6⟩,
  ⟨1,123,3⟩,⟨2,90,1⟩,⟨2,102,1⟩,⟨2,123,9⟩,
  ⟨3,91,11⟩,⟨4,39,1⟩,⟨4,92,1⟩,⟨4,124,9⟩,
  ⟨5,93,11⟩,⟨6,94,11⟩,⟨7,95,7⟩,⟨8,43,1⟩,
  ⟨8,108,1⟩,⟨8,111,9⟩,⟨9,109,11⟩,⟨10,110,11⟩,
  ⟨11,91,2⟩,⟨11,111,5⟩,⟨12,47,11⟩,⟨13,47,2⟩,
  ⟨13,93,2⟩,⟨13,109,2⟩,⟨13,111,1⟩,⟨14,94,2⟩,
  ⟨14,110,2⟩,⟨14,111,3⟩,⟨16,51,1⟩,⟨16,116,1⟩,
  ⟨16,119,9⟩,⟨17,117,11⟩,⟨18,118,11⟩,⟨19,119,7⟩,
  ⟨20,55,11⟩,⟨21,55,2⟩,⟨21,117,2⟩,⟨21,119,3⟩,
  ⟨22,118,2⟩,⟨22,119,5⟩,⟨24,59,11⟩,⟨25,59,2⟩,
  ⟨25,123,5⟩,⟨26,123,7⟩,⟨28,63,7⟩,⟨35,123,5⟩,
  ⟨35,127,2⟩,⟨88,124,4⟩,⟨88,127,3⟩,⟨100,127,7⟩}

theorem pathWeighted_promotes :
    ∀ e∈pathWeightedEdges,∃ b∈pathModuleMasks,e.source|||b=e.target := by
  decide

theorem pathWeighted_row :
    ∀ a∈pathMaskBoard,signedImageDeficit (pathWeightedMaskScore a)≤outgoingCredit pathWeightedEdges a := by
  decide

theorem pathWeighted_column :
    ∀ a∈pathMaskBoard,incomingCredit pathWeightedEdges a≤max 0 (pathWeightedMaskScore a) := by
  decide

#print axioms pathWeighted_row
#print axioms pathWeighted_column
#print axioms pathWeighted_promotes
end UnionClosedBoundary
