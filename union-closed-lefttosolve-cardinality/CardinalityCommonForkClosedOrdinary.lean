import CardinalityCommonForkMaskData

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def branch0Known : Finset ℕ := {5}
private def branch0Denied : Finset ℕ := ∅
private def branch0Allowed : Finset ℕ := range 32 \ branch0Denied
private def branch0Board : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,
  12,13,14,15,16,17,18,19,20,21,22,23,
  24,25,26,27,28,29,30,31,37,38,39,45,
  46,47,53,54,55,56,57,58,59,60,61,62,
  63}
private def branch0Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,39,2⟩,⟨0,61,4⟩,⟨1,57,2⟩,⟨1,63,2⟩,
  ⟨2,58,2⟩,⟨2,62,2⟩,⟨3,59,2⟩,⟨4,60,2⟩,
  ⟨4,62,2⟩,⟨5,63,2⟩,⟨6,63,2⟩,⟨8,45,2⟩,
  ⟨8,46,2⟩,⟨9,47,2⟩,⟨10,15,2⟩,⟨12,47,2⟩,
  ⟨16,53,2⟩,⟨16,54,2⟩,⟨17,55,2⟩,⟨18,23,2⟩,
  ⟨20,55,2⟩,⟨24,29,2⟩}
private theorem branch0Cover : maskUnionProduct branch0Allowed commonForkMasks⊆branch0Board := by decide
private theorem branch0Rows :
    ∀ a∈branch0Board,signedImageDeficit (commonForkOrdinaryScore a)≤outgoingCredit branch0Edges a := by decide
private theorem branch0Cols :
    ∀ a∈branch0Board,incomingCredit branch0Edges a≤max 0 (commonForkOrdinaryScore a) := by decide
private theorem branch0Transitions :
    ∀ e∈branch0Edges,∀ x∈branch0Allowed,e.source∈commonForkMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch0Known x) commonForkMasks := by decide

private def branch1Known : Finset ℕ := {1,3}
private def branch1Denied : Finset ℕ := {5}
private def branch1Allowed : Finset ℕ := range 32 \ branch1Denied
private def branch1Board : Finset ℕ := {0,1,2,3,4,6,7,8,9,10,11,12,
  13,14,15,16,17,18,19,20,21,22,23,24,
  25,26,27,28,29,30,31,37,38,39,45,46,
  47,53,54,55,56,57,58,59,60,61,62,63}
private def branch1Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,39,2⟩,⟨0,57,2⟩,⟨0,59,2⟩,⟨1,59,2⟩,
  ⟨1,61,2⟩,⟨2,58,2⟩,⟨2,61,2⟩,⟨3,63,2⟩,
  ⟨4,60,2⟩,⟨4,62,2⟩,⟨6,62,2⟩,⟨8,45,2⟩,
  ⟨8,46,2⟩,⟨9,47,2⟩,⟨10,47,2⟩,⟨12,15,2⟩,
  ⟨16,53,2⟩,⟨16,54,2⟩,⟨17,55,2⟩,⟨18,55,2⟩,
  ⟨20,23,2⟩,⟨24,27,2⟩}
private theorem branch1Cover : maskUnionProduct branch1Allowed commonForkMasks⊆branch1Board := by decide
private theorem branch1Rows :
    ∀ a∈branch1Board,signedImageDeficit (commonForkOrdinaryScore a)≤outgoingCredit branch1Edges a := by decide
private theorem branch1Cols :
    ∀ a∈branch1Board,incomingCredit branch1Edges a≤max 0 (commonForkOrdinaryScore a) := by decide
private theorem branch1Transitions :
    ∀ e∈branch1Edges,∀ x∈branch1Allowed,e.source∈commonForkMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch1Known x) commonForkMasks := by decide

private def branch2Known : Finset ℕ := {1}
private def branch2Denied : Finset ℕ := {5,3}
private def branch2Allowed : Finset ℕ := range 32 \ branch2Denied
private def branch2Board : Finset ℕ := {0,1,2,4,6,7,8,9,10,11,12,13,
  14,15,16,17,18,19,20,21,22,23,24,25,
  26,27,28,29,30,31,37,38,39,45,46,47,
  53,54,55,56,57,58,59,60,61,62,63}
private def branch2Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,39,2⟩,⟨0,57,2⟩,⟨0,61,2⟩,⟨1,61,2⟩,
  ⟨1,63,2⟩,⟨2,58,2⟩,⟨2,59,2⟩,⟨4,60,2⟩,
  ⟨4,62,2⟩,⟨6,62,2⟩,⟨8,45,2⟩,⟨8,46,2⟩,
  ⟨9,47,2⟩,⟨10,59,2⟩,⟨12,47,2⟩,⟨16,53,2⟩,
  ⟨16,54,2⟩,⟨17,55,2⟩,⟨18,55,2⟩,⟨20,63,2⟩,
  ⟨24,63,2⟩}
private theorem branch2Cover : maskUnionProduct branch2Allowed commonForkMasks⊆branch2Board := by decide
private theorem branch2Rows :
    ∀ a∈branch2Board,signedImageDeficit (commonForkOrdinaryScore a)≤outgoingCredit branch2Edges a := by decide
private theorem branch2Cols :
    ∀ a∈branch2Board,incomingCredit branch2Edges a≤max 0 (commonForkOrdinaryScore a) := by decide
private theorem branch2Transitions :
    ∀ e∈branch2Edges,∀ x∈branch2Allowed,e.source∈commonForkMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch2Known x) commonForkMasks := by decide

private def branch3Known : Finset ℕ := ∅
private def branch3Denied : Finset ℕ := {5,1}
private def branch3Allowed : Finset ℕ := range 32 \ branch3Denied
private def branch3Board : Finset ℕ := {0,2,3,4,6,7,8,9,10,11,12,13,
  14,15,16,17,18,19,20,21,22,23,24,25,
  26,27,28,29,30,31,37,38,39,45,46,47,
  53,54,55,56,57,58,59,60,61,62,63}
private def branch3Edges : Finset (LocalCreditEdge ℕ) :=
  {⟨0,39,2⟩,⟨0,61,4⟩,⟨2,58,2⟩,⟨2,62,2⟩,
  ⟨3,59,2⟩,⟨4,60,2⟩,⟨4,62,2⟩,⟨6,63,2⟩,
  ⟨8,45,2⟩,⟨8,46,2⟩,⟨9,57,2⟩,⟨10,47,2⟩,
  ⟨12,47,2⟩,⟨16,53,2⟩,⟨16,54,2⟩,⟨17,55,2⟩,
  ⟨18,55,2⟩,⟨20,63,2⟩,⟨24,63,2⟩}
private theorem branch3Cover : maskUnionProduct branch3Allowed commonForkMasks⊆branch3Board := by decide
private theorem branch3Rows :
    ∀ a∈branch3Board,signedImageDeficit (commonForkOrdinaryScore a)≤outgoingCredit branch3Edges a := by decide
private theorem branch3Cols :
    ∀ a∈branch3Board,incomingCredit branch3Edges a≤max 0 (commonForkOrdinaryScore a) := by decide
private theorem branch3Transitions :
    ∀ e∈branch3Edges,∀ x∈branch3Allowed,e.source∈commonForkMasks.image (fun b => x|||b) →
      e.target∈maskUnionProduct (closedMaskReach branch3Known x) commonForkMasks := by decide

theorem commonFork_ordinary_closed_masks (I : Finset ℕ) (rangeBound : I⊆range 32)
    (cl : ∀ a∈I,∀ b∈I,a|||b∈I) :
    0≤∑ a∈maskUnionProduct I commonForkMasks,commonForkOrdinaryScore a := by
  by_cases h0 : 5∈I
  · refine conditional_mask_transport I branch0Allowed branch0Known commonForkMasks branch0Board
      commonForkOrdinaryScore ?_ ?_ cl branch0Cover branch0Edges branch0Rows branch0Cols branch0Transitions
    · intro x xi
      refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
      simp [branch0Denied]
    · intro x xi
      simp only [branch0Known,mem_singleton] at xi
      subst x
      exact h0
  · by_cases h1 : 1∈I
    · by_cases h2 : 3∈I
      · refine conditional_mask_transport I branch1Allowed branch1Known commonForkMasks branch1Board
          commonForkOrdinaryScore ?_ ?_ cl branch1Cover branch1Edges branch1Rows branch1Cols branch1Transitions
        · intro x xi
          refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
          intro dx
          simp only [branch1Denied,mem_singleton] at dx
          subst x
          exact h0 xi
        · intro x xi
          simp only [branch1Known,mem_insert,mem_singleton] at xi
          rcases xi with rfl|rfl
          · exact h1
          · exact h2
      · refine conditional_mask_transport I branch2Allowed branch2Known commonForkMasks branch2Board
          commonForkOrdinaryScore ?_ ?_ cl branch2Cover branch2Edges branch2Rows branch2Cols branch2Transitions
        · intro x xi
          refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
          intro dx
          simp only [branch2Denied,mem_insert,mem_singleton] at dx
          rcases dx with rfl|rfl
          · exact h0 xi
          · exact h2 xi
        · intro x xi
          simp only [branch2Known,mem_singleton] at xi
          subst x
          exact h1
    · refine conditional_mask_transport I branch3Allowed branch3Known commonForkMasks branch3Board
        commonForkOrdinaryScore ?_ ?_ cl branch3Cover branch3Edges branch3Rows branch3Cols branch3Transitions
      · intro x xi
        refine mem_sdiff.mpr ⟨rangeBound xi,?_⟩
        intro dx
        simp only [branch3Denied,mem_insert,mem_singleton] at dx
        rcases dx with rfl|rfl
        · exact h0 xi
        · exact h1 xi
      · intro x xi
        simp only [branch3Known,notMem_empty] at xi

#print axioms commonFork_ordinary_closed_masks
end UnionClosedBoundary
