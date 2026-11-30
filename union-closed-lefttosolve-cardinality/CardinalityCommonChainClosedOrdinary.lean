import CardinalityCommonChainMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def branch0Known : Finset ℕ := {2}
private def branch0Denied : Finset ℕ := ∅
private def branch0Allowed : Finset ℕ := range 16 \ branch0Denied
private def branch0Board : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,
  12,13,14,15,19,23,26,27,28,29,30,31}
private def branch0Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,19,1⟩,⟨0,26,1⟩,⟨0,27,3⟩,⟨1,29,3⟩,
  ⟨2,30,3⟩,⟨3,31,1⟩,⟨4,23,3⟩,⟨5,7,1⟩,
  ⟨6,31,1⟩,⟨8,28,1⟩,⟨8,31,2⟩,⟨9,11,1⟩,
  ⟨10,31,1⟩,⟨12,14,1⟩}
private theorem branch0Cover : maskUnionProduct branch0Allowed commonChainMasks⊆branch0Board := by decide
private theorem branch0Rows :
    ∀ a∈branch0Board,signedImageDeficit (commonChainOrdinaryScore a)≤outgoingCredit branch0Edges a := by decide
private theorem branch0Cols :
    ∀ a∈branch0Board,incomingCredit branch0Edges a≤max 0 (commonChainOrdinaryScore a) := by decide
private theorem branch0Transitions :
    ∀ e∈branch0Edges,∀ x∈branch0Allowed,e.source∈commonChainMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch0Known x) commonChainMasks := by decide

private def branch1Known : Finset ℕ := ∅
private def branch1Denied : Finset ℕ := {2}
private def branch1Allowed : Finset ℕ := range 16 \ branch1Denied
private def branch1Board : Finset ℕ := {0,1,3,4,5,6,7,8,9,10,11,12,
  13,14,15,19,23,26,27,28,29,30,31}
private def branch1Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,19,1⟩,⟨0,26,1⟩,⟨0,27,3⟩,⟨1,29,3⟩,
  ⟨3,31,1⟩,⟨4,23,3⟩,⟨5,31,1⟩,⟨6,30,1⟩,
  ⟨8,28,1⟩,⟨8,30,2⟩,⟨9,31,1⟩,⟨10,31,1⟩,
  ⟨12,31,1⟩}
private theorem branch1Cover : maskUnionProduct branch1Allowed commonChainMasks⊆branch1Board := by decide
private theorem branch1Rows :
    ∀ a∈branch1Board,signedImageDeficit (commonChainOrdinaryScore a)≤outgoingCredit branch1Edges a := by decide
private theorem branch1Cols :
    ∀ a∈branch1Board,incomingCredit branch1Edges a≤max 0 (commonChainOrdinaryScore a) := by decide
private theorem branch1Transitions :
    ∀ e∈branch1Edges,∀ x∈branch1Allowed,e.source∈commonChainMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch1Known x) commonChainMasks := by decide

theorem commonChain_ordinary_closed_masks (I : Finset ℕ) (rangeBound : I⊆range 16)
    (cl : ∀ a∈I,∀ b∈I,a|||b∈I) :
    0≤∑ a∈maskUnionProduct I commonChainMasks,commonChainOrdinaryScore a := by
  by_cases h0 : 2∈I
  · refine conditional_mask_transport I branch0Allowed branch0Known commonChainMasks branch0Board
      commonChainOrdinaryScore ?_ ?_ cl branch0Cover branch0Edges branch0Rows branch0Cols branch0Transitions
    · intro x xi
      refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
      simp [branch0Denied]
    · intro x xi
      simp only [branch0Known,mem_singleton] at xi
      subst x
      exact h0
  · refine conditional_mask_transport I branch1Allowed branch1Known commonChainMasks branch1Board
      commonChainOrdinaryScore ?_ ?_ cl branch1Cover branch1Edges branch1Rows branch1Cols branch1Transitions
    · intro x xi
      refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
      intro dx
      simp only [branch1Denied,mem_singleton] at dx
      subst x
      exact h0 xi
    · intro x xi
      simp only [branch1Known,notMem_empty] at xi

#print axioms commonChain_ordinary_closed_masks
end UnionClosedBoundary
